//! Rules that pattern-match one file's syntax, and the context they share.

pub mod ai_artifact_leak;
pub mod ai_prose_comment;
pub mod alibi_comment;
pub mod any_type;
pub mod array_callback_return;
pub mod assert_never_throws;
pub mod astra_wave2;
pub mod async_promise_executor;
pub mod await_in_loop;
pub mod boolean_naming;
pub mod boolean_positional_args;
pub mod boolean_state_soup;
pub mod callback_pyramid;
pub mod catastrophic_regex;
pub mod catch_falls_through;
pub mod cognitive_complexity;
pub mod command_injection;
pub mod compat_shim;
pub mod console_log;
pub mod constant_binary_expression;
pub mod control_flow_as_table;
pub mod deep_nesting;
pub mod defensive_fallback_chain;
pub mod delivery;
pub mod derived_state_effect;
pub mod double_cast;
pub mod dropped_error_cause;
pub mod duplicate_case;
pub mod duplicate_settlement;
pub mod duplicate_store_factory;
pub mod early_let_mutation;
pub mod effect_fetch_setstate;
pub mod else_after_exit;
pub mod empty_string_sentinel;
pub mod exclusive_optional_fields;
pub mod feature_envy;
pub mod finally_overrides_error;
pub mod flag_parameter;
pub mod focused_test;
pub mod history_comment;
pub mod hoist_regex;
pub mod hoistable_inner_function;
pub mod hot_path_allocation;
pub mod identical_branches;
pub mod identical_operands;
pub mod identity_mapper;
pub mod ignored_pure_return;
pub mod import_alias;
pub mod imported_state_mutation;
pub mod impossible_length_check;
pub mod in_narrowing;
pub mod json_roundtrip_clone;
pub mod leaked_listener;
pub mod local_symbol_key;
pub mod log_and_rethrow;
pub mod long_comment;
pub mod long_condition;
pub mod loose_equality;
pub mod low_cohesion_class;
pub mod low_cohesion_module;
pub mod map_without_return;
pub mod micro_helper_fragmentation;
pub mod mined_rules;
pub mod mirrored_expectation;
pub mod missing_jsx_key;
pub mod mixed_positional_options;
pub mod mixed_responsibility_name;
pub mod module_state;
pub mod monkey_patch;
pub mod narration_comment;
pub mod nested_ternary;
pub mod non_null_assertion;
pub mod over_mocked_test;
pub mod overlapping_cleanup;
pub mod pack_bindings;
pub mod pack_modules;
pub mod pack_operators;
pub mod pack_react;
pub mod pack_tests;
pub mod pack_text;
pub mod param_mutation;
pub mod pillar2_bugs;
pub mod predicate_returns_non_boolean;
pub mod promise_constructor_antipattern;
pub mod prototype_pollution_key;
pub mod race_timer_leak;
pub mod raw_sql;
pub mod redundant_array_pass;
pub mod redundant_state_flag;
pub mod repeated_condition;
pub mod repeated_literal;
pub mod rethrow_only_catch;
pub mod rollback_array;
pub mod roundtrip_conversion;
pub mod rules_of_hooks;
pub mod sequential_await;
pub mod side_effect_ternary;
pub mod silent_guard;
pub mod single_use_alias;
pub mod skipped_test;
pub mod stale_check_after_await;
pub mod stale_parameter_doc;
pub mod stateless_class;
pub mod stringly_typed_params;
pub mod stub_implementation;
pub mod stuck_inflight_flag;
pub mod swallowed_error;
pub mod switch_fallthrough;
pub mod sync_named_async;
pub mod tautological_assertion;
pub mod tautological_jsdoc;
pub mod template_curly_in_string;
pub mod test_mode_branch;
pub mod then_chain;
pub mod then_truthiness;
pub mod time_in_test;
pub mod todo_without_link;
pub mod too_many_positional;
pub mod trivial_test;
pub mod try_named_throws;
pub mod ts_ignore;
pub mod type_assertion;
pub mod unawaited_async_assertion;
pub mod unbounded_concurrency;
pub mod unchecked_cast_helper;
pub mod uncleared_interval;
pub mod unload_listener;
pub mod unprecedented_bugs;
pub mod unreachable_code;
pub mod unreasoned_disable;
pub mod unreleased_reader;
pub mod unsafe_html_sink;
pub mod unsafe_negation;
pub mod unstable_store_args;
pub mod unthrowing_try;
pub mod unused_binding;
pub mod unused_parameter;
pub mod unvalidated_parse;
pub mod vague_error_message;
pub mod variable_shadowing;
pub mod wall_clock_assertion;
pub mod wave3_bugs;
pub mod weak_assertions;
pub mod weak_boundary_type;
pub mod workaround_without_link;
pub mod wrapper_registry;
pub mod zombie_branch;

use super::FilePolicy;
use super::fingerprint;
use super::index::{Index, Tables};
use crate::finding::{Finding, RuleId, Span};
use crate::model::{FileKind, JsxRuntime, RepoPath};
use crate::rules::Rule;
use oxc_ast::ast::{Argument, ArrowFunctionBody, CallExpression, Comment, Expression, PropertyKey, Statement, TSAccessibility};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::{AstNode, NodeId, Semantic, SymbolId};
use oxc_span::GetSpan;
use std::cell::OnceCell;

pub type LocalCheck = fn(&Cx<'_, '_>, &mut Vec<Finding>);

/// A syntax pack: one walk over a file's nodes, each of its rules an arm of the walk's `match`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pack {
    Bindings,
    Operators,
    Modules,
    React,
    Text,
    Tests,
}

impl Pack {
    pub const ALL: [Pack; 6] = [Pack::Bindings, Pack::Operators, Pack::Modules, Pack::React, Pack::Text, Pack::Tests];

    pub fn walk(self) -> LocalCheck {
        match self {
            Pack::Bindings => pack_bindings::walk,
            Pack::Operators => pack_operators::walk,
            Pack::Modules => pack_modules::walk,
            Pack::React => pack_react::walk,
            Pack::Text => pack_text::walk,
            Pack::Tests => pack_tests::walk,
        }
    }
}

/// Dispatch once in semantic order. Rules consume their candidates in registry order, including forward references.
struct Dispatch {
    kinds: Vec<Vec<NodeId>>,
    starts: Vec<StartBounds>,
    effects: Vec<oxc_span::Span>,
}

// Syntax traversal can visit a later offset first, for example in a destructuring assignment.
struct StartBounds {
    prefix_max: u32,
    suffix_min: u32,
}

impl Dispatch {
    fn new(cx: &Cx) -> Self {
        let mut kinds = vec![Vec::new(); usize::from(oxc_ast::ast_kind::AST_TYPE_MAX) + 1];
        let mut starts = Vec::with_capacity(cx.semantic.nodes().len());
        let mut effects = Vec::new();
        let mut prefix_max = 0;
        for node in cx.nodes() {
            let kind = node.kind().ty();
            kinds[kind as usize].push(node.id());
            let span = node.span();
            prefix_max = prefix_max.max(span.start);
            starts.push(StartBounds { prefix_max, suffix_min: span.start });
            if matches!(
                kind,
                AstType::CallExpression
                    | AstType::NewExpression
                    | AstType::AwaitExpression
                    | AstType::AssignmentExpression
                    | AstType::UpdateExpression
                    | AstType::YieldExpression
                    | AstType::TaggedTemplateExpression
                    | AstType::ImportExpression
            ) {
                effects.push(span);
            }
        }
        let mut suffix_min = u32::MAX;
        for bounds in starts.iter_mut().rev() {
            suffix_min = suffix_min.min(bounds.suffix_min);
            bounds.suffix_min = suffix_min;
        }
        // A containing call can end outside the query even when a nested effect ends inside it.
        effects.sort_unstable_by_key(|s| s.start);
        let mut end = u32::MAX;
        for effect in effects.iter_mut().rev() {
            end = end.min(effect.end);
            effect.end = end;
        }
        Self { kinds, starts, effects }
    }
}

pub struct Cx<'s, 'a> {
    pub semantic: &'s Semantic<'a>,
    path: &'s RepoPath,
    lines: &'s LineIndex<'s>,
    pub kind: FileKind,
    pub jsx: JsxRuntime,
    policy: &'s FilePolicy<'s>,
    tables: OnceCell<Tables>,
    dispatch: OnceCell<Dispatch>,
}

impl<'s, 'a> Cx<'s, 'a> {
    pub fn new(
        semantic: &'s Semantic<'a>,
        path: &'s RepoPath,
        lines: &'s LineIndex<'s>,
        kind: FileKind,
        policy: &'s FilePolicy<'s>,
    ) -> Self {
        Cx { semantic, path, lines, kind, jsx: policy.jsx, policy, tables: OnceCell::new(), dispatch: OnceCell::new() }
    }

    /// The file's shared lookups, built on first use and once per file.
    pub fn index(&self) -> Index<'_> {
        Index::new(self.semantic, self.tables.get_or_init(|| Tables::new(self)))
    }

    fn dispatch(&self) -> &Dispatch {
        self.dispatch.get_or_init(|| Dispatch::new(self))
    }

    fn of_kind(&self, kind: AstType) -> impl Iterator<Item = &'s AstNode<'a>> + '_ {
        let nodes = self.semantic.nodes();
        self.dispatch().kinds[kind as usize].iter().map(move |&id| nodes.get_node(id))
    }

    // Merge the requested kinds by node ID so mixed-kind checks retain their original finding order.
    fn of_kinds<const N: usize>(&self, kinds: [AstType; N]) -> impl Iterator<Item = &'s AstNode<'a>> + '_ {
        let nodes = self.semantic.nodes();
        let dispatch = self.dispatch();
        let mut lists = kinds.map(|kind| dispatch.kinds[kind as usize].as_slice());
        std::iter::from_fn(move || {
            let (i, id) = lists.iter().enumerate().filter_map(|(i, list)| Some((i, *list.first()?))).min_by_key(|&(_, id)| id)?;
            lists[i] = &lists[i][1..];
            Some(nodes.get_node(id))
        })
    }

    fn functions(&self) -> impl Iterator<Item = &'s AstNode<'a>> + '_ {
        self.of_kinds([AstType::Function, AstType::ArrowFunctionExpression])
    }

    fn has_jsx(&self) -> bool {
        self.of_kinds([AstType::JSXElement, AstType::JSXFragment]).next().is_some()
    }

    fn node_at(&self, span: oxc_span::Span) -> Option<NodeId> {
        self.in_span(span).find(|node| node.span() == span).map(AstNode::id)
    }

    fn in_span(&self, span: oxc_span::Span) -> impl Iterator<Item = &'s AstNode<'a>> {
        let starts = &self.dispatch().starts;
        let first = starts.partition_point(|s| s.prefix_max < span.start);
        let end = starts.partition_point(|s| s.suffix_min <= span.end);
        let nodes = self.semantic.nodes();
        (first..end).map(move |i| nodes.get_node(NodeId::from_usize(i))).filter(move |n| span.contains_inclusive(n.span()))
    }

    pub fn path(&self) -> &'s RepoPath {
        self.path
    }

    /// The file's package has reached 1.0 and is published.
    pub fn released(&self) -> bool {
        self.policy.released
    }

    /// A command-line entry, which owns the process: a manifest's `bin` target, a `cli` or `bin` file, or a hashbang script.
    pub fn is_bin(&self) -> bool {
        self.policy.bin || self.semantic.nodes().program().hashbang.is_some()
    }

    pub fn is_test(&self) -> bool {
        self.kind == FileKind::Test
    }

    pub fn strict(&self) -> bool {
        self.policy.policy.strict
    }

    /// The configured limit of a rule that has one.
    pub fn max(&self, rule: &'static Rule) -> u32 {
        self.policy.policy.max(rule, self.path)
    }

    pub fn text(&self) -> &'a str {
        self.semantic.source_text()
    }

    /// Each comment with its text between the delimiters.
    pub fn comments(&self) -> impl Iterator<Item = (&'s Comment, &'a str)> + '_ {
        let text = self.text();
        self.semantic.comments().iter().map(move |c| (c, c.content_span().source_text(text)))
    }

    /// Ancestors of `node`, nearest first, without itself.
    pub fn ancestors(&self, node: NodeId) -> impl Iterator<Item = (NodeId, AstKind<'a>)> + '_ {
        let nodes = self.semantic.nodes();
        nodes.ancestor_ids(node).map(move |id| (id, nodes.kind(id)))
    }

    /// The nearest function-like node around `node`.
    pub fn enclosing_function(&self, node: NodeId) -> Option<NodeId> {
        self.ancestors(node).find(|(_, kind)| is_function(kind)).map(|(id, _)| id)
    }

    /// A finding about a span of text that is no node, such as a comment: anchored at the
    /// innermost declaration around it, keyed by `subject`.
    pub fn text_finding(&self, rule: &'static Rule, start: u32, end: u32, subject: &str, message: String) -> Finding {
        let around = self
            .nodes()
            .filter(|n| {
                let span = n.kind().span();
                span.start <= start && end <= span.end
            })
            .last()
            .map(|n| n.id());
        let anchor = around.map_or_else(|| crate::finding::MODULE_ANCHOR.to_string(), |n| fingerprint::anchor(self.semantic, n));
        Finding::new(rule, self.path, self.span(start, end), &anchor, subject, message)
    }

    pub fn nodes(&self) -> impl Iterator<Item = &'s AstNode<'a>> {
        self.semantic.nodes().iter()
    }

    /// The nearest ancestor that is not a parenthesized expression.
    pub fn parent(&self, node: NodeId) -> (NodeId, AstKind<'a>) {
        let nodes = self.semantic.nodes();
        let mut id = nodes.parent_id(node);
        while let AstKind::ParenthesizedExpression(_) = nodes.kind(id) {
            id = nodes.parent_id(id);
        }
        (id, nodes.kind(id))
    }

    pub fn span(&self, start: u32, end: u32) -> Span {
        self.lines.span(start, end)
    }

    pub fn finding(&self, rule: &'static Rule, node: NodeId, message: String) -> Finding {
        let span = self.semantic.nodes().kind(node).span();
        Finding {
            rule: RuleId::of(rule),
            path: self.path.clone(),
            span: self.span(span.start, span.end),
            anchor: fingerprint::anchor(self.semantic, node),
            content: fingerprint::content(self.semantic, node),
            measure: 1,
            message,
            witness: Vec::new(),
            evidence: Default::default(),
            trace: Vec::new(),
        }
    }
}

/// The statements of a function's block body; none for an arrow with an expression body.
pub fn function_statements<'a>(kind: &AstKind<'a>) -> Option<&'a [Statement<'a>]> {
    match kind {
        AstKind::Function(f) => f.body.as_ref().map(|b| b.statements.as_slice()),
        AstKind::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(b) => Some(&b.statements),
            _ => None,
        },
        _ => None,
    }
}

/// Whether control can run past the end of `statements`: false when every path returns, throws,
/// breaks or continues. Loops other than `while (true)` and `for (;;)` count as finishing.
pub fn can_complete(statements: &[Statement]) -> bool {
    statements.iter().all(completes)
}

fn completes(statement: &Statement) -> bool {
    match statement {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::BreakStatement(_) | Statement::ContinueStatement(_) => {
            false
        }
        Statement::BlockStatement(b) => can_complete(&b.body),
        Statement::IfStatement(i) => completes(&i.consequent) || i.alternate.as_ref().is_none_or(completes),
        Statement::TryStatement(t) => {
            let finally = t.finalizer.as_ref().is_none_or(|f| can_complete(&f.body));
            finally && (can_complete(&t.block.body) || t.handler.as_ref().is_some_and(|h| can_complete(&h.body.body)))
        }
        Statement::SwitchStatement(s) => {
            let has_default = s.cases.iter().any(|c| c.test.is_none());
            !has_default || s.cases.last().is_some_and(|c| can_complete(&c.consequent)) || s.cases.iter().any(|c| breaks_out(&c.consequent))
        }
        Statement::LabeledStatement(l) => completes(&l.body) || labeled_break(&l.body),
        Statement::WhileStatement(w) => !is_true(&w.test) || breaks_out(std::slice::from_ref(&w.body)),
        Statement::ForStatement(f) => f.test.as_ref().is_some_and(|t| !is_true(t)) || breaks_out(std::slice::from_ref(&f.body)),
        _ => true,
    }
}

fn is_true(e: &Expression) -> bool {
    matches!(e.get_inner_expression(), Expression::BooleanLiteral(b) if b.value)
}

/// An unlabeled `break` in `statements` that leaves the loop or `switch` around them.
fn breaks_out(statements: &[Statement]) -> bool {
    statements.iter().any(|s| match s {
        Statement::BreakStatement(b) => b.label.is_none(),
        Statement::BlockStatement(b) => breaks_out(&b.body),
        Statement::IfStatement(i) => {
            breaks_out(std::slice::from_ref(&i.consequent)) || i.alternate.as_ref().is_some_and(|a| breaks_out(std::slice::from_ref(a)))
        }
        Statement::TryStatement(t) => {
            breaks_out(&t.block.body)
                || t.handler.as_ref().is_some_and(|h| breaks_out(&h.body.body))
                || t.finalizer.as_ref().is_some_and(|f| breaks_out(&f.body))
        }
        Statement::LabeledStatement(l) => breaks_out(std::slice::from_ref(&l.body)),
        _ => false,
    })
}

/// Any labeled `break` under a labeled statement: it may target that label.
fn labeled_break(statement: &Statement) -> bool {
    match statement {
        Statement::BreakStatement(b) => b.label.is_some(),
        Statement::BlockStatement(b) => b.body.iter().any(labeled_break),
        Statement::IfStatement(i) => labeled_break(&i.consequent) || i.alternate.as_ref().is_some_and(labeled_break),
        Statement::ForStatement(f) => labeled_break(&f.body),
        Statement::ForInStatement(f) => labeled_break(&f.body),
        Statement::ForOfStatement(f) => labeled_break(&f.body),
        Statement::WhileStatement(w) => labeled_break(&w.body),
        Statement::DoWhileStatement(w) => labeled_break(&w.body),
        Statement::SwitchStatement(s) => s.cases.iter().any(|c| c.consequent.iter().any(labeled_break)),
        Statement::TryStatement(t) => {
            t.block.body.iter().any(labeled_break)
                || t.handler.as_ref().is_some_and(|h| h.body.body.iter().any(labeled_break))
                || t.finalizer.as_ref().is_some_and(|f| f.body.iter().any(labeled_break))
        }
        _ => false,
    }
}

/// Effects count anywhere inside the expression's span, including nested function bodies.
pub fn is_pure(cx: &Cx, e: &Expression) -> bool {
    let span = e.span();
    let effects = &cx.dispatch().effects;
    let first = effects.partition_point(|effect| effect.start < span.start);
    effects.get(first).is_none_or(|effect| effect.end > span.end)
}

/// Whether a symbol is a function's parameter, a destructured one included.
pub fn is_parameter(cx: &Cx, symbol: SymbolId) -> bool {
    let declaration = cx.semantic.scoping().symbol_declaration(symbol);
    std::iter::once(cx.semantic.nodes().kind(declaration)).chain(cx.ancestors(declaration).map(|(_, k)| k)).find_map(|k| match k {
        AstKind::FormalParameter(_) => Some(true),
        AstKind::VariableDeclarator(_) | AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => Some(false),
        _ => None,
    }) == Some(true)
}

pub fn is_function(kind: &AstKind) -> bool {
    matches!(kind, AstKind::Function(_) | AstKind::ArrowFunctionExpression(_))
}

impl<'s, 'a> Cx<'s, 'a> {
    /// A function literal passed straight to a call or a JSX attribute: `items.map(x => …)`, `onClick={() => …}`.
    pub fn is_callback(&self, function: NodeId) -> bool {
        let span = self.semantic.nodes().kind(function).span();
        match self.parent(function).1 {
            AstKind::CallExpression(call) => call.callee.span() != span,
            AstKind::NewExpression(_) | AstKind::JSXExpressionContainer(_) => true,
            _ => false,
        }
    }

    /// Names of overload signatures: a function or method of that name with a body implements them.
    pub fn overloaded_names(&self) -> std::collections::BTreeSet<&'a str> {
        let mut names = std::collections::BTreeSet::new();
        for node in self.of_kinds([AstType::Function, AstType::MethodDefinition]) {
            match node.kind() {
                AstKind::Function(f) if f.body.is_none() => names.extend(f.id.as_ref().map(|id| id.name.as_str())),
                AstKind::MethodDefinition(m) if m.value.body.is_none() => {
                    names.extend(key_name(&m.key));
                }
                _ => {}
            }
        }
        names
    }

    /// A signature its author does not choose alone: a callback whose caller fixes the parameters,
    /// an overload implementation, or a method of a class that implements or extends another.
    pub fn signature_is_imposed(&self, function: NodeId, overloaded: &std::collections::BTreeSet<&str>) -> bool {
        if self.is_callback(function) {
            return true;
        }
        let nodes = self.semantic.nodes();
        if let AstKind::Function(f) = nodes.kind(function)
            && f.id.as_ref().is_some_and(|id| overloaded.contains(id.name.as_str()))
        {
            return true;
        }
        let (method, parent) = self.parent(function);
        let (AstKind::MethodDefinition(_) | AstKind::PropertyDefinition(_)) = parent else { return false };
        if let AstKind::MethodDefinition(m) = parent
            && key_name(&m.key).is_some_and(|n| overloaded.contains(n))
        {
            return true;
        }
        self.ancestors(method).find_map(|(_, kind)| match kind {
            AstKind::Class(class) => Some(class.heritage.is_some() || !class.implements.is_empty()),
            _ => None,
        }) == Some(true)
    }

    /// The name a function goes by: its own, its variable's, its method's or property's.
    pub fn function_name(&self, function: NodeId) -> Option<&'a str> {
        if let AstKind::Function(f) = self.semantic.nodes().kind(function)
            && let Some(id) = &f.id
        {
            return Some(id.name.as_str());
        }
        match self.parent(function).1 {
            AstKind::VariableDeclarator(d) => d.id.get_binding_identifier().map(|id| id.name.as_str()),
            AstKind::MethodDefinition(m) => key_name(&m.key),
            AstKind::PropertyDefinition(p) => key_name(&p.key),
            AstKind::ObjectProperty(p) => key_name(&p.key),
            _ => None,
        }
    }

    /// Whether `node` lies inside `outer`'s span.
    pub fn within(&self, node: NodeId, outer: oxc_span::Span) -> bool {
        let span = self.semantic.nodes().kind(node).span();
        outer.start <= span.start && span.end <= outer.end
    }
}

impl<'s, 'a> Cx<'s, 'a> {
    /// The symbol a function is bound to: `function f`, `const f = () => …`.
    pub fn function_symbol(&self, function: NodeId) -> Option<SymbolId> {
        if let AstKind::Function(f) = self.semantic.nodes().kind(function)
            && let Some(id) = &f.id
        {
            return id.symbol_id.get();
        }
        match self.parent(function).1 {
            AstKind::VariableDeclarator(d) => d.id.get_binding_identifier().and_then(|id| id.symbol_id.get()),
            _ => None,
        }
    }

    /// Whether a symbol leaves its file: declared under `export`, or named by `export { … }` or `export default`.
    pub fn is_exported(&self, symbol: SymbolId) -> bool {
        let scoping = self.semantic.scoping();
        let declared = self.ancestors(scoping.symbol_declaration(symbol)).any(|(_, kind)| {
            matches!(kind, AstKind::ExportDeclaration(_) | AstKind::ExportNamedDeclaration(_) | AstKind::ExportDefaultDeclaration(_))
        });
        declared
            || scoping
                .get_resolved_references(symbol)
                .any(|r| matches!(self.parent(r.node_id()).1, AstKind::ExportSpecifier(_) | AstKind::ExportDefaultDeclaration(_)))
    }

    /// Every call of a symbol that the file only calls: never exported, passed, stored or read
    /// otherwise. Uses in types do not count.
    pub fn only_calls(&self, symbol: SymbolId) -> Option<Vec<&'a CallExpression<'a>>> {
        if self.is_exported(symbol) {
            return None;
        }
        let nodes = self.semantic.nodes();
        let mut calls = Vec::new();
        for reference in self.semantic.scoping().get_resolved_references(symbol).filter(|r| !r.is_type()) {
            let span = nodes.kind(reference.node_id()).span();
            match self.parent(reference.node_id()).1 {
                AstKind::CallExpression(call) if call.callee.get_inner_expression().span() == span => calls.push(call),
                _ => return None,
            }
        }
        Some(calls)
    }

    /// Whether other modules can call a function: an exported function, or a public method of an
    /// exported class.
    pub fn is_exported_function(&self, function: NodeId) -> bool {
        if let Some(symbol) = self.function_symbol(function) {
            return self.is_exported(symbol);
        }
        let (method, AstKind::MethodDefinition(m)) = self.parent(function) else { return false };
        let private = m.accessibility == Some(TSAccessibility::Private) || matches!(m.key, PropertyKey::PrivateIdentifier(_));
        let class = self.ancestors(method).find_map(|(_, kind)| match kind {
            AstKind::Class(c) => Some(c.id.as_ref().and_then(|id| id.symbol_id.get())),
            _ => None,
        });
        !private && class.flatten().is_some_and(|symbol| self.is_exported(symbol))
    }

    /// The statements of the block, function body or program that holds `node` directly.
    pub fn sibling_statements(&self, node: NodeId) -> Option<&'a [Statement<'a>]> {
        match self.parent(node).1 {
            AstKind::BlockStatement(b) => Some(&b.body),
            AstKind::FunctionBody(b) => Some(&b.statements),
            AstKind::Program(p) => Some(&p.body),
            _ => None,
        }
    }

    /// Whether the comment at `index`, or another in the run of comments on consecutive lines
    /// around it, holds a URL.
    pub fn links_nearby(&self, index: usize) -> bool {
        let comments = self.semantic.comments();
        let text = self.text();
        let adjacent = |i: usize| {
            let between = &text[comments[i].span.end as usize..comments[i + 1].span.start as usize];
            between.trim().is_empty() && between.matches('\n').count() <= 1
        };
        let mut first = index;
        while first > 0 && adjacent(first - 1) {
            first -= 1;
        }
        let mut last = index;
        while last + 1 < comments.len() && adjacent(last) {
            last += 1;
        }
        comments[first..=last].iter().any(|c| has_url(c.content_span().source_text(text)))
    }

    /// The node a comment documents: the outermost node starting at the first token after it.
    pub fn commented_node(&self, comment: &Comment) -> Option<NodeId> {
        self.nodes()
            .filter(|n| !matches!(n.kind(), AstKind::Program(_)) && n.kind().span().start == comment.attached_to)
            .max_by_key(|n| (n.kind().span().end, std::cmp::Reverse(n.id())))
            .map(|n| n.id())
    }

    /// A comment that is the only thing on its line or lines.
    pub fn stands_alone(&self, comment: &Comment) -> bool {
        let text = self.text();
        let line_start = text[..comment.span.start as usize].rfind('\n').map_or(0, |i| i + 1);
        text[line_start..comment.span.start as usize].trim().is_empty()
    }

    /// Each comment's text with slopzero rule ids blanked out: naming `compat-shim` in a
    /// directive is not a compatibility shim.
    pub fn prose(&self) -> impl Iterator<Item = (&Comment, &str)> {
        self.index().prose()
    }

    pub fn comment_finding(&self, rule: &'static Rule, comment: &Comment, message: String) -> Finding {
        let body = comment.content_span().source_text(self.text());
        self.text_finding(rule, comment.span.start, comment.span.end, body.trim(), message)
    }
}

/// The property names along a callee: `test.describe.only` → `test`, `describe`, `only`;
/// `it.each(rows)` → `it`, `each`.
pub fn callee_chain<'a>(callee: &Expression<'a>) -> Vec<&'a str> {
    let mut chain = Vec::new();
    let mut current = callee.get_inner_expression();
    loop {
        match current {
            Expression::Identifier(id) => {
                chain.push(id.name.as_str());
                break;
            }
            Expression::StaticMemberExpression(m) => {
                chain.push(m.property.name.as_str());
                current = m.object.get_inner_expression();
            }
            Expression::CallExpression(c) => current = c.callee.get_inner_expression(),
            _ => break,
        }
    }
    chain.reverse();
    chain
}

/// Modifiers that keep `it`/`test` a test block.
const TEST_MODIFIERS: &[&str] = &["only", "skip", "each", "concurrent", "todo", "fails", "failing", "sequential", "fixme", "for"];

/// `it(…)`, `test.only(…)`, `it.each(rows)(…)`: a call that declares one test.
pub fn is_test_call(call: &CallExpression) -> bool {
    let chain = callee_chain(&call.callee);
    matches!(chain.first(), Some(&("it" | "test"))) && chain[1..].iter().all(|m| TEST_MODIFIERS.contains(m))
}

/// One `expect(subject)…matcher(args)` assertion.
pub struct Assertion<'b, 'a> {
    pub matcher: &'a str,
    pub negated: bool,
    pub subject: Option<&'b Expression<'a>>,
    pub arguments: &'b [Argument<'a>],
}

/// The assertion a call makes when it is the matcher of an `expect(…)` chain.
pub fn assertion<'b, 'a>(call: &'b CallExpression<'a>) -> Option<Assertion<'b, 'a>> {
    let Expression::StaticMemberExpression(matcher) = &call.callee else { return None };
    let mut negated = false;
    let mut object = matcher.object.get_inner_expression();
    while let Expression::StaticMemberExpression(m) = object {
        match m.property.name.as_str() {
            "not" => negated = !negated,
            "resolves" | "rejects" => {}
            _ => return None,
        }
        object = m.object.get_inner_expression();
    }
    let Expression::CallExpression(expect) = object else { return None };
    if callee_chain(&expect.callee).first() != Some(&"expect") {
        return None;
    }
    let subject = expect.arguments.first().and_then(Argument::as_expression);
    Some(Assertion { matcher: matcher.property.name.as_str(), negated, subject, arguments: &call.arguments })
}

/// The text of a comment without delimiters and JSDoc stars, one entry per line.
pub fn comment_lines(body: &str) -> Vec<&str> {
    body.lines().map(|l| l.trim().trim_start_matches('*').trim()).collect()
}

/// A property key written as a name or a string: `a` in `{ a: 1 }`, `'a'` in `{ 'a': 1 }`.
pub fn key_name<'a>(key: &PropertyKey<'a>) -> Option<&'a str> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
        PropertyKey::StaticStringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

/// Lowercase words of an identifier: `loadAndSave` → `load`, `and`, `save`; `MAX_BYTES` → `max`, `bytes`.
pub fn words(name: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut current = String::new();
    let chars: Vec<char> = name.chars().collect();
    for (i, c) in chars.iter().enumerate() {
        if !c.is_alphanumeric() {
            if !current.is_empty() {
                out.push(std::mem::take(&mut current));
            }
            continue;
        }
        let boundary =
            c.is_uppercase() && !current.is_empty() && (chars[i - 1].is_lowercase() || chars.get(i + 1).is_some_and(|n| n.is_lowercase()));
        if boundary {
            out.push(std::mem::take(&mut current));
        }
        current.extend(c.to_lowercase());
    }
    if !current.is_empty() {
        out.push(current);
    }
    out
}

/// Whether `phrase` occurs in lowercase `text` with a word boundary on both sides.
pub fn has_phrase(text: &str, phrase: &str) -> bool {
    text.match_indices(phrase).any(|(i, _)| {
        let before = text[..i].chars().next_back().is_none_or(|c| !c.is_alphanumeric());
        let after = text[i + phrase.len()..].chars().next().is_none_or(|c| !c.is_alphanumeric());
        before && after
    })
}

/// The name a call goes by: `f` in `f()`, `m` in `a.b.m()`.
pub fn callee_name<'a>(callee: &Expression<'a>) -> Option<&'a str> {
    match callee.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        _ => None,
    }
}

/// The identifier a member chain or call chain starts from: `describe` in `describe.each(rows)(…)`.
pub fn root_name<'a>(e: &Expression<'a>) -> Option<&'a str> {
    match e.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => root_name(&m.object),
        Expression::ComputedMemberExpression(m) => root_name(&m.object),
        Expression::CallExpression(c) => root_name(&c.callee),
        _ => None,
    }
}

/// `process.env` or `import.meta.env`.
pub fn is_env(e: &Expression) -> bool {
    let Expression::StaticMemberExpression(m) = e.get_inner_expression() else { return false };
    m.property.name == "env"
        && match m.object.get_inner_expression() {
            Expression::Identifier(id) => id.name == "process",
            Expression::ImportMeta(_) => true,
            _ => false,
        }
}

pub fn has_url(text: &str) -> bool {
    text.contains("://") || text.contains("github.com/") || text.contains("/issues/") || text.contains("/pull/")
}

/// Byte offset to 1-based line and column, columns counted in characters.
pub struct LineIndex<'t> {
    text: &'t str,
    starts: Vec<u32>,
}

impl<'t> LineIndex<'t> {
    pub fn new(text: &'t str) -> Self {
        let starts = std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i as u32 + 1)).collect();
        LineIndex { text, starts }
    }

    pub fn span(&self, start: u32, end: u32) -> Span {
        let line = self.starts.partition_point(|s| *s <= start);
        let line_start = self.starts[line - 1] as usize;
        let column = self.text.get(line_start..start as usize).map_or(0, |s| s.chars().count()) + 1;
        Span { start, end, line: line as u32, column: column as u32 }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::front::parse;
    use crate::snapshot::Snapshot;
    use oxc_allocator::Allocator;
    use oxc_semantic::SemanticBuilder;

    fn with_source(source: &str, check: impl FnOnce(&Cx)) {
        let allocator = Allocator::default();
        let path = RepoPath::new("source.ts");
        let parsed = parse(&allocator, &path, source);
        assert!(parsed.diagnostics.is_empty());
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let lines = LineIndex::new(source);
        let policy = Policy::load(&Snapshot::from_texts(&[]), &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let file = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, bin: false, policy: &policy };
        let cx = Cx::new(&semantic, &path, &lines, file.kind, &file);
        check(&cx);
    }

    #[test]
    fn purity_counts_only_effects_wholly_inside_the_expression() {
        let cases = [
            ("before()", false),
            ("pure.value", true),
            ("after()", false),
            ("() => { throw error }", true),
            ("() => { throw makeError() }", false),
            ("function () { return () => (x = 1) }", false),
            ("async () => await value", false),
            ("function* () { yield 1 }", false),
            ("x++", false),
            ("new Thing()", false),
            ("tag`text`", false),
            ("import('./dep')", false),
        ];
        let args = cases.map(|(expr, _)| expr).join(", ");
        with_source(&format!("outer({args})"), |cx| {
            let AstKind::CallExpression(call) = cx.of_kind(AstType::CallExpression).next().unwrap().kind() else { unreachable!() };
            assert_eq!(call.arguments.len(), cases.len());
            for (arg, (expr, pure)) in call.arguments.iter().zip(cases) {
                assert_eq!(is_pure(cx, arg.as_expression().unwrap()), pure, "{expr}");
            }
        });
    }

    #[test]
    fn mixed_kinds_and_span_lookups_keep_preorder_at_shared_boundaries() {
        with_source("const item = new Box(get()).read(); done()", |cx| {
            let calls = cx.of_kinds([AstType::NewExpression, AstType::CallExpression]);
            let sites: Vec<_> = calls.map(|n| n.span().source_text(cx.text())).collect();
            assert_eq!(sites, ["new Box(get()).read()", "new Box(get())", "get()", "done()"]);
            let node = cx.of_kind(AstType::NewExpression).next().unwrap();
            assert_eq!(cx.node_at(node.span()), Some(node.id()));
            let inner = cx.in_span(node.span()).filter(|n| matches!(n.kind(), AstKind::CallExpression(_)));
            assert_eq!(inner.map(|n| n.span().source_text(cx.text())).collect::<Vec<_>>(), ["get()"]);
        });
    }
}
