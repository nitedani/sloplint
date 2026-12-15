//! Pack E, tests: how a test file calls its runner.

use super::{Cx, callee_chain};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::pack_rule;
use oxc_ast::ast::{Argument, ArrowFunctionBody, CallExpression, Expression, FormalParameters, ImportOrExportKind, Statement};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::{GetSpan, Span};
use std::collections::{BTreeMap, BTreeSet};

pack_rule!(
    CONDITIONAL_EXPECT_IN_TEST,
    "conditional-expect-in-test",
    Tests,
    P1,
    Tests,
    Local,
    "An `expect` inside an `if`, a `catch` or a callback that may not run: the test passes without checking it",
    "assert unconditionally, with `expect.assertions(n)` or `rejects`"
);

pack_rule!(
    STANDALONE_EXPECT_OUTSIDE_TEST,
    "standalone-expect-outside-test",
    Tests,
    P1,
    Tests,
    Local,
    "An `expect` outside any `it` or `test`, or in a `describe` body: it runs at collection time, not as a test",
    "move it into a test"
);

pack_rule!(
    INVALID_EXPECT_CALL,
    "invalid-expect-call",
    Tests,
    P1,
    Tests,
    Local,
    "`expect(x)` with no matcher, `expect()` with no value, or a matcher that is not called (`.toBeTruthy`)",
    "call a matcher: `expect(x).toBe(y)`"
);

pack_rule!(
    INVALID_DESCRIBE_CALLBACK,
    "invalid-describe-callback",
    Tests,
    P1,
    Tests,
    Local,
    "An `async` `describe` callback or one that returns a value: its tests are collected after the suite closes",
    "make the callback synchronous, and do the async work in `beforeAll`"
);

pack_rule!(
    DUPLICATE_TEST_TITLE_OR_HOOK,
    "duplicate-test-title-or-hook",
    Tests,
    P2,
    Tests,
    Local,
    "Two tests with one title in a suite, or the same hook twice: reports cannot tell them apart",
    "give each test its own title, and merge the hooks"
);

pack_rule!(
    TEST_RETURN_AND_DONE_ANTIPATTERN,
    "test-return-and-done-antipattern",
    Tests,
    P2,
    Tests,
    Local,
    "A test that takes `done` and also returns a promise: the runner fails it or waits on one of them only",
    "use one: return the promise, or call `done`"
);

pack_rule!(
    CONCURRENT_SNAPSHOT_WITHOUT_LOCAL_CONTEXT,
    "concurrent-snapshot-without-local-context",
    Tests,
    P1,
    Tests,
    Local,
    "`toMatchSnapshot` in a `test.concurrent` with the global `expect`: concurrent tests write each other's snapshots",
    "use the test's own `expect` from its context argument"
);

pack_rule!(
    EXPORT_OR_HOISTING_BUG_IN_TEST,
    "export-or-hoisting-bug-in-test",
    Tests,
    P2,
    Tests,
    Local,
    "An `export` from a test file, or a variable read inside a hoisted `vi.mock` factory before its declaration",
    "move the export to a module, and use `vi.hoisted` for mock state"
);

const SUITES: &[&str] = &["describe", "context", "suite"];
const SUITE_MODIFIERS: &[&str] =
    &["only", "skip", "each", "concurrent", "sequential", "shuffle", "todo", "skipIf", "runIf", "serial", "parallel", "fixme", "for"];
const TEST_MODIFIERS: &[&str] =
    &["only", "skip", "each", "concurrent", "todo", "fails", "failing", "sequential", "fixme", "for", "skipIf", "runIf"];
const HOOKS: &[&str] = &["beforeEach", "afterEach", "beforeAll", "afterAll", "before", "after"];
/// Modifiers whose calls may run in place of one another, or that name a table of tests.
const VARIANTS: &[&str] = &["each", "for", "todo", "skipIf", "runIf"];
const SNAPSHOT_MATCHERS: &[&str] = &[
    "toMatchSnapshot",
    "toMatchInlineSnapshot",
    "toThrowErrorMatchingSnapshot",
    "toThrowErrorMatchingInlineSnapshot",
    "toMatchFileSnapshot",
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Block {
    Suite,
    Test,
    Hook,
}

/// What a function literal passed to the runner is.
#[derive(Clone, Copy)]
struct Role {
    block: Block,
    concurrent: bool,
}

/// The runners a file's imports and globals name. A runner the file does not name may still be
/// configured globally, so rules that hold for one runner only stay silent without it.
#[derive(Default)]
struct Runner {
    vitest: bool,
    jest: bool,
    mocha: bool,
    playwright: bool,
    node_test: bool,
}

/// A call to the runner that declares a suite, a test or a hook, and the callback it registers.
struct Registration<'a> {
    call: &'a CallExpression<'a>,
    node: NodeId,
    block: Block,
    chain: Vec<&'a str>,
}

fn block_of(chain: &[&str]) -> Option<Block> {
    let modifiers = |rest: &[&str], allowed: &[&str]| rest.iter().all(|m| allowed.contains(m));
    match chain {
        [first, rest @ ..] if SUITES.contains(first) && modifiers(rest, SUITE_MODIFIERS) => Some(Block::Suite),
        ["test", "describe", rest @ ..] if modifiers(rest, SUITE_MODIFIERS) => Some(Block::Suite),
        [hook] | ["test", hook] if HOOKS.contains(hook) && (chain.len() == 1 || !matches!(*hook, "before" | "after")) => Some(Block::Hook),
        ["it" | "test", rest @ ..] if modifiers(rest, TEST_MODIFIERS) => Some(Block::Test),
        _ => None,
    }
}

/// The function literal a runner call registers: its first function argument.
fn callback_of<'b, 'a>(call: &'b CallExpression<'a>) -> Option<(NodeId, Callback<'b, 'a>)> {
    call.arguments.iter().find_map(|a| match a {
        Argument::FunctionExpression(f) => {
            Some((f.node_id(), Callback { is_async: f.r#async, params: &f.params, body: Body::Function(f) }))
        }
        Argument::ArrowFunctionExpression(f) => {
            Some((f.node_id(), Callback { is_async: f.r#async, params: &f.params, body: Body::Arrow(f) }))
        }
        _ => None,
    })
}

struct Callback<'b, 'a> {
    is_async: bool,
    params: &'b FormalParameters<'a>,
    body: Body<'b, 'a>,
}

enum Body<'b, 'a> {
    Function(&'b oxc_ast::ast::Function<'a>),
    Arrow(&'b oxc_ast::ast::ArrowFunctionExpression<'a>),
}

impl<'b, 'a> Callback<'b, 'a> {
    /// The value it returns at its own level: an arrow's expression body, or a `return` argument.
    fn returned(&self) -> Option<&'b Expression<'a>> {
        let statements = match self.body {
            Body::Arrow(f) => match &f.body {
                ArrowFunctionBody::FunctionBody(b) => &b.statements,
                _ => return f.body.as_expression(),
            },
            Body::Function(f) => &f.body.as_ref()?.statements,
        };
        returned_from(statements)
    }
}

/// The argument of a `return` among `statements`, nested blocks included, functions excluded.
fn returned_from<'b, 'a>(statements: &'b [Statement<'a>]) -> Option<&'b Expression<'a>> {
    statements.iter().find_map(|s| match s {
        Statement::ReturnStatement(r) => r.argument.as_ref(),
        Statement::BlockStatement(b) => returned_from(&b.body),
        Statement::IfStatement(i) => returned_from(std::slice::from_ref(&i.consequent))
            .or_else(|| i.alternate.as_ref().and_then(|a| returned_from(std::slice::from_ref(a)))),
        Statement::TryStatement(t) => returned_from(&t.block.body),
        _ => None,
    })
}

/// `expect(x)`, `expect.soft(x)`, `expect.poll(fn)`: the call a matcher chain starts from.
fn is_expect_base(call: &CallExpression) -> bool {
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) => id.name == "expect",
        Expression::StaticMemberExpression(m) => {
            matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "expect")
                && matches!(m.property.name.as_str(), "soft" | "poll" | "element")
        }
        _ => false,
    }
}

/// `x.then(…)`, `x.catch(…)`: a promise method named on the call.
fn promise_method<'a>(call: &CallExpression<'a>) -> Option<&'a str> {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
    matches!(m.property.name.as_str(), "then" | "catch" | "finally").then_some(m.property.name.as_str())
}

/// The pack's one walk over the file.
pub fn walk(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Test {
        return;
    }
    let mut runner = Runner::default();
    let mut roles: BTreeMap<NodeId, Role> = BTreeMap::new();
    let mut registrations = Vec::new();
    let (mut expects, mut snapshots, mut mocks, mut exports) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut imported = BTreeSet::new();
    for node in cx.of_kinds([
        AstType::CallExpression,
        AstType::ImportDeclaration,
        AstType::ExpressionStatement,
        AstType::ExportDeclaration,
        AstType::ExportNamedDeclaration,
        AstType::ExportFromDeclaration,
        AstType::ExportDefaultDeclaration,
        AstType::ExportAllDeclaration,
    ]) {
        match node.kind() {
            AstKind::CallExpression(call) => {
                let chain = callee_chain(&call.callee);
                match chain.first() {
                    Some(&"vi") => runner.vitest = true,
                    Some(&"jest") => runner.jest = true,
                    _ => {}
                }
                if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                    && SNAPSHOT_MATCHERS.contains(&m.property.name.as_str())
                {
                    snapshots.push((node.id(), call));
                }
                if let Some(block) = block_of(&chain) {
                    if let Some((callback, _)) = callback_of(call) {
                        let inherited = cx.ancestors(node.id()).any(|(id, _)| roles.get(&id).is_some_and(|r| r.concurrent));
                        roles.insert(callback, Role { block, concurrent: inherited || chain.contains(&"concurrent") });
                    }
                    registrations.push(Registration { call, node: node.id(), block, chain });
                } else if is_expect_base(call) {
                    expects.push((node.id(), call));
                } else if matches!(chain.as_slice(), ["vi" | "jest", "mock"]) {
                    mocks.push(call);
                }
            }
            AstKind::ImportDeclaration(d) => {
                let source = d.source.value.as_str().unwrap_or_default();
                if d.import_kind == ImportOrExportKind::Value {
                    imported.insert(without_extension(source));
                }
                runner.vitest |= source == "vitest" || source.starts_with("vitest/") || source.starts_with("@vitest/");
                runner.jest |= source == "@jest/globals";
                runner.mocha |= source == "mocha";
                runner.playwright |= matches!(source, "@playwright/test" | "playwright/test");
                runner.node_test |= source == "node:test";
            }
            AstKind::ExpressionStatement(s) => invalid_expect(cx, node.id(), &s.expression, out),
            AstKind::ExportDeclaration(d) if !d.declaration.is_type() && !d.declaration.declare() => exports.push(node.id()),
            AstKind::ExportNamedDeclaration(d) if d.export_kind == ImportOrExportKind::Value => exports.push(node.id()),
            AstKind::ExportFromDeclaration(d) if d.export_kind == ImportOrExportKind::Value => exports.push(node.id()),
            AstKind::ExportDefaultDeclaration(_) | AstKind::ExportAllDeclaration(_) => exports.push(node.id()),
            _ => {}
        }
    }
    let declares_tests = registrations.iter().any(|r| r.block != Block::Hook);
    let root = cx.semantic.nodes().program().node_id();
    let at_module_level = registrations.iter().any(|r| r.block != Block::Hook && container(cx, r.node, &roles).is_some_and(|c| c == root));
    let mut conditional_seen = BTreeSet::new();
    for (node, call) in &expects {
        standalone_expect(cx, *node, &roles, declares_tests, out);
        if call.arguments.is_empty() && matches!(call.callee.get_inner_expression(), Expression::Identifier(_)) {
            out.push(cx.finding(&INVALID_EXPECT_CALL, *node, "`expect()` has no value to check".to_string()));
        }
        conditional_expect(cx, *node, &roles, &mut conditional_seen, out);
    }
    for registration in &registrations {
        describe_callback(cx, registration, &runner, out);
        done_and_promise(cx, registration, &runner, out);
    }
    duplicates(cx, &registrations, &roles, out);
    for (node, call) in &snapshots {
        concurrent_snapshot(cx, *node, call, &roles, out);
    }
    if at_module_level {
        for node in exports {
            let message = "a test file that exports runs its tests again in every file that imports it".to_string();
            out.push(cx.finding(&EXPORT_OR_HOISTING_BUG_IN_TEST, node, message));
        }
    }
    for call in mocks {
        let mocked = call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression);
        if let Some(Expression::StringLiteral(s)) = mocked
            && imported.contains(without_extension(s.value.as_str().unwrap_or_default()))
        {
            hoisted_factory(cx, call, out);
        }
    }
}

/// A module specifier without its script extension: `./api.js` and `./api` name one module.
fn without_extension(specifier: &str) -> &str {
    [".js", ".ts", ".tsx", ".jsx", ".mjs", ".mts"].iter().find_map(|e| specifier.strip_suffix(e)).unwrap_or(specifier)
}

// ---- invalid-expect-call ----

/// `expect(x);` with no matcher, and `expect(x).toBeTruthy;` with a matcher that is never called.
fn invalid_expect(cx: &Cx, node: NodeId, expression: &Expression, out: &mut Vec<Finding>) {
    match expression.get_inner_expression() {
        Expression::CallExpression(call) if is_expect_base(call) => {
            out.push(cx.finding(&INVALID_EXPECT_CALL, node, "`expect(…)` has no matcher, so it checks nothing".to_string()));
        }
        Expression::StaticMemberExpression(m) => {
            let name = m.property.name.as_str();
            let matcher = name.starts_with("to") && name[2..].starts_with(|c: char| c.is_ascii_uppercase());
            if (matcher || matches!(name, "not" | "resolves" | "rejects")) && starts_from_expect(&m.object) {
                let message = format!("`.{name}` is read and never called, so it checks nothing");
                out.push(cx.finding(&INVALID_EXPECT_CALL, node, message));
            }
        }
        _ => {}
    }
}

/// Whether a member chain starts from an `expect(…)` call.
fn starts_from_expect(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::CallExpression(call) => is_expect_base(call),
        Expression::StaticMemberExpression(m) => starts_from_expect(&m.object),
        _ => false,
    }
}

// ---- standalone-expect-outside-test ----

/// An `expect` whose nearest function is a suite's callback, or that has no function around it in
/// a file that declares tests. Helpers and hooks may assert for the test that calls them.
fn standalone_expect(cx: &Cx, node: NodeId, roles: &BTreeMap<NodeId, Role>, declares_tests: bool, out: &mut Vec<Finding>) {
    let message = match cx.enclosing_function(node) {
        Some(function) if roles.get(&function).is_some_and(|r| r.block == Block::Suite) => {
            "this `expect` runs while the suite is collected, not inside a test"
        }
        None if declares_tests => "this `expect` runs when the file loads, not inside a test",
        _ => return,
    };
    out.push(cx.finding(&STANDALONE_EXPECT_OUTSIDE_TEST, node, message.to_string()));
}

// ---- conditional-expect-in-test ----

/// An `expect` inside a test that does not count its assertions, and that runs only under a `catch`
/// whose `try` does not fail on its own, in a `.catch` callback, or under an `if`, a ternary or an
/// `&&` with no assertion on the other side whose condition reads a value the test computed. A
/// condition on a mode the test runs in, `if (isDev)`, picks the checks that apply to that mode.
fn conditional_expect(cx: &Cx, node: NodeId, roles: &BTreeMap<NodeId, Role>, seen: &mut BTreeSet<NodeId>, out: &mut Vec<Finding>) {
    let text = cx.text();
    let source = |span: Span| &text[span.start as usize..span.end as usize];
    let asserts = |span: Span| source(span).contains("expect");
    let mut child = cx.semantic.nodes().kind(node).span();
    let mut reason = None;
    let mut conditions: Vec<(Span, &str)> = Vec::new();
    for (id, kind) in cx.ancestors(node) {
        match kind {
            AstKind::IfStatement(i) if !i.test.span().contains_inclusive(child) => {
                let in_consequent = i.consequent.span().contains_inclusive(child);
                let other = if in_consequent { i.alternate.as_ref().map(GetSpan::span) } else { Some(i.consequent.span()) };
                // A branch that returns or throws leaves the other path to the statements after the `if`.
                let after =
                    (in_consequent && i.alternate.is_none() && !super::can_complete(std::slice::from_ref(&i.consequent))).then(|| {
                        cx.sibling_statements(id)
                            .unwrap_or_default()
                            .iter()
                            .filter(|s| s.span().start >= i.span.end)
                            .any(|s| asserts(s.span()))
                    });
                if other.is_none_or(|s| !asserts(s)) && after != Some(true) {
                    conditions.push((i.test.span(), "only when this `if` holds"));
                }
            }
            AstKind::ConditionalExpression(c) if !c.test.span().contains_inclusive(child) => {
                let other = if c.consequent.span().contains_inclusive(child) { c.alternate.span() } else { c.consequent.span() };
                if !asserts(other) {
                    conditions.push((c.test.span(), "only in one branch of this conditional"));
                }
            }
            AstKind::LogicalExpression(l) if l.right.span().contains_inclusive(child) => {
                conditions.push((l.left.span(), "only when the left side of this condition allows it"));
            }
            AstKind::CatchClause(_) => {
                let (statement, AstKind::TryStatement(t)) = cx.parent(id) else { break };
                let after = cx.sibling_statements(statement).unwrap_or_default().iter().filter(|s| s.span().start >= t.span.end);
                if !fails_on_its_own(t.block.body.iter().chain(after)) {
                    reason.get_or_insert("only when the `try` above throws");
                }
            }
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => {
                if let Some(role) = roles.get(&id) {
                    let body = super::function_statements(&kind)
                        .map(|b| Span::new(b.first().map_or(kind.span().end, |s| s.span().start), kind.span().end));
                    let computed = |&(condition, _): &(Span, &str)| body.is_some_and(|body| reads_local(cx, condition, body));
                    let reason = reason.or_else(|| conditions.iter().find(|c| computed(c)).map(|(_, r)| *r));
                    if role.block == Block::Test
                        && let Some(reason) = reason
                        && !source(kind.span()).contains("expect.assertions(")
                        && !text.contains("expect.hasAssertions(")
                        && seen.insert(node)
                    {
                        let message = format!("this `expect` runs {reason}, and the test passes without it");
                        out.push(cx.finding(&CONDITIONAL_EXPECT_IN_TEST, node, message));
                    }
                    return;
                }
                let AstKind::CallExpression(call) = cx.parent(id).1 else { return };
                let catches = match promise_method(call) {
                    Some("catch") => true,
                    Some("then") => call.arguments.get(1).is_some_and(|a| a.span() == kind.span()),
                    _ => false,
                };
                if !catches {
                    return;
                }
                reason = Some("only when the promise rejects");
            }
            _ => {}
        }
        child = kind.span();
    }
}

/// Whether `condition` reads a variable declared in `body` other than a loop's variable: a value
/// the test computed, not the mode or the table row it runs with.
fn reads_local(cx: &Cx, condition: Span, body: Span) -> bool {
    let scoping = cx.semantic.scoping();
    cx.in_span(condition).any(|n| {
        let AstKind::IdentifierReference(id) = n.kind() else { return false };
        let Some(symbol) = scoping.get_reference(id.reference_id()).symbol_id() else { return false };
        let declaration = scoping.symbol_declaration(symbol);
        let in_loop_head =
            cx.ancestors(declaration).take(3).any(|(_, k)| matches!(k, AstKind::ForOfStatement(_) | AstKind::ForInStatement(_)));
        body.contains_inclusive(cx.semantic.nodes().kind(declaration).span()) && !in_loop_head
    })
}

/// Statements that fail the test when the `try` before the `catch` does not throw: a `throw`, a
/// call of `fail()`, `expect.fail()` or `expect.unreachable()`, or an assertion of one literal
/// against another, `expect(true).toBe(false)`.
fn fails_on_its_own<'b, 'a: 'b>(statements: impl IntoIterator<Item = &'b Statement<'a>>) -> bool {
    statements.into_iter().any(|s| match s {
        Statement::ThrowStatement(_) => true,
        Statement::ExpressionStatement(e) => match e.expression.get_inner_expression() {
            Expression::CallExpression(call) => {
                matches!(super::callee_name(&call.callee), Some("fail" | "unreachable"))
                    || super::assertion(call).is_some_and(|a| always_fails(&a))
            }
            _ => false,
        },
        _ => false,
    })
}

fn always_fails(assertion: &super::Assertion) -> bool {
    let literal = |e: &Expression| match e.get_inner_expression() {
        Expression::BooleanLiteral(b) => Some(b.value.to_string()),
        Expression::NumericLiteral(n) => Some(n.value.to_string()),
        Expression::StringLiteral(s) => s.value.as_str().map(|v| format!("{v:?}")),
        Expression::NullLiteral(_) => Some("null".to_string()),
        _ => None,
    };
    let Some(subject) = assertion.subject.and_then(literal) else { return false };
    let expected = assertion.arguments.first().and_then(Argument::as_expression).and_then(literal);
    let differs = match assertion.matcher {
        "toBe" | "toEqual" | "toStrictEqual" => expected.is_some_and(|e| e != subject),
        "toBeTruthy" => matches!(subject.as_str(), "false" | "0" | "null" | "\"\""),
        "toBeFalsy" => !matches!(subject.as_str(), "false" | "0" | "null" | "\"\""),
        _ => false,
    };
    differs != assertion.negated
}

// ---- invalid-describe-callback ----

/// An `async` suite callback, or one that returns a value, under a runner that collects suites
/// synchronously: Jest, Mocha and Playwright. Vitest and `node:test` await the callback.
fn describe_callback(cx: &Cx, registration: &Registration, runner: &Runner, out: &mut Vec<Finding>) {
    if registration.block != Block::Suite || !(runner.jest || runner.mocha || runner.playwright) {
        return;
    }
    let Some((id, callback)) = callback_of(registration.call) else { return };
    let message = if callback.is_async {
        "this `describe` callback is `async`: tests it declares after an `await` are never collected"
    } else if callback.returned().is_some() {
        "this `describe` callback returns a value: the runner expects it to declare tests and return nothing"
    } else {
        return;
    };
    out.push(cx.finding(&INVALID_DESCRIBE_CALLBACK, id, message.to_string()));
}

// ---- test-return-and-done-antipattern ----

/// A test or hook callback that takes `done` and is `async` or returns a promise chain. Vitest and
/// Playwright pass a context object first, so a `done` there is no callback.
fn done_and_promise(cx: &Cx, registration: &Registration, runner: &Runner, out: &mut Vec<Finding>) {
    if registration.block == Block::Suite || runner.vitest || runner.playwright || registration.chain.iter().any(|m| VARIANTS.contains(m)) {
        return;
    }
    let Some((id, callback)) = callback_of(registration.call) else { return };
    let position = usize::from(runner.node_test && registration.block == Block::Test);
    let Some(param) = callback.params.items.get(position) else { return };
    if param.pattern.get_binding_identifier().is_none_or(|b| b.name != "done") {
        return;
    }
    let returns_promise = callback.returned().is_some_and(|e| match e.get_inner_expression() {
        Expression::CallExpression(call) => promise_method(call).is_some(),
        Expression::NewExpression(new) => matches!(new.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Promise"),
        _ => false,
    });
    if callback.is_async || returns_promise {
        let what = if callback.is_async { "is `async`" } else { "returns a promise" };
        out.push(cx.finding(&TEST_RETURN_AND_DONE_ANTIPATTERN, id, format!("this callback takes `done` and also {what}")));
    }
}

// ---- duplicate-test-title-or-hook ----

/// Tests with one literal title, or one hook declared twice with the same body, as statements of
/// the same suite body or of the file. Calls under an `if` or in a loop are not compared.
fn duplicates(cx: &Cx, registrations: &[Registration], roles: &BTreeMap<NodeId, Role>, out: &mut Vec<Finding>) {
    let mut first: BTreeMap<(NodeId, Block, String), u32> = BTreeMap::new();
    for registration in registrations.iter().filter(|r| r.block != Block::Suite) {
        if registration.chain.iter().any(|m| VARIANTS.contains(m)) {
            continue;
        }
        let Some(container) = container(cx, registration.node, roles) else { continue };
        let key = match registration.block {
            Block::Hook => {
                let name = registration.chain.last().expect("a hook has a name");
                format!("{name}:{}", super::super::fingerprint::content(cx.semantic, registration.node))
            }
            _ => match registration.call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
                Some(Expression::StringLiteral(s)) => s.value.as_str().unwrap_or_default().to_string(),
                Some(Expression::TemplateLiteral(t)) if t.expressions.is_empty() => t.quasis[0].value.raw.to_string(),
                _ => continue,
            },
        };
        let line = cx.semantic.nodes().kind(registration.node).span();
        let line = cx.span(line.start, line.end).line;
        match first.get(&(container, registration.block, key.clone())) {
            Some(earlier) => {
                let message = match registration.block {
                    Block::Hook => {
                        let name = registration.chain.last().expect("a hook has a name");
                        format!("the same `{name}` again in this suite, after the one on line {earlier}: it runs twice")
                    }
                    _ => format!("a second test titled \"{key}\" in this suite, after the one on line {earlier}"),
                };
                out.push(cx.finding(&DUPLICATE_TEST_TITLE_OR_HOOK, registration.node, message));
            }
            None => {
                first.insert((container, registration.block, key), line);
            }
        }
    }
}

/// The suite callback or program whose body holds the call as a statement.
fn container(cx: &Cx, call: NodeId, roles: &BTreeMap<NodeId, Role>) -> Option<NodeId> {
    let (statement, AstKind::ExpressionStatement(_)) = cx.parent(call) else { return None };
    match cx.parent(statement) {
        (program, AstKind::Program(_)) => Some(program),
        (body, AstKind::FunctionBody(_)) => {
            let function = cx.parent(body).0;
            roles.get(&function).is_some_and(|r| r.block == Block::Suite).then_some(function)
        }
        _ => None,
    }
}

// ---- concurrent-snapshot-without-local-context ----

/// A snapshot matcher inside a concurrent test whose `expect` is not the test's own.
fn concurrent_snapshot(cx: &Cx, node: NodeId, call: &CallExpression, roles: &BTreeMap<NodeId, Role>, out: &mut Vec<Finding>) {
    let Expression::StaticMemberExpression(matcher) = call.callee.get_inner_expression() else { return };
    let Some(expect) = expect_identifier(&matcher.object) else { return };
    let Some(test) = cx.ancestors(node).find(|(id, _)| roles.get(id).is_some_and(|r| r.block == Block::Test)).map(|(id, _)| id) else {
        return;
    };
    if !roles[&test].concurrent {
        return;
    }
    let scoping = cx.semantic.scoping();
    let local = scoping
        .get_reference(expect.reference_id())
        .symbol_id()
        .is_some_and(|symbol| cx.within(scoping.symbol_declaration(symbol), cx.semantic.nodes().kind(test).span()));
    if !local {
        let message =
            format!("`{}` in a concurrent test uses the shared `expect`: take `expect` from the test's context", matcher.property.name);
        out.push(cx.finding(&CONCURRENT_SNAPSHOT_WITHOUT_LOCAL_CONTEXT, node, message));
    }
}

/// The `expect` identifier a matcher chain starts from.
fn expect_identifier<'b, 'a>(e: &'b Expression<'a>) -> Option<&'b oxc_ast::ast::IdentifierReference<'a>> {
    match e.get_inner_expression() {
        Expression::CallExpression(call) if is_expect_base(call) => match call.callee.get_inner_expression() {
            Expression::Identifier(id) => Some(id),
            Expression::StaticMemberExpression(m) => match m.object.get_inner_expression() {
                Expression::Identifier(id) => Some(id),
                _ => None,
            },
            _ => None,
        },
        Expression::StaticMemberExpression(m) => expect_identifier(&m.object),
        _ => None,
    }
}

// ---- export-or-hoisting-bug-in-test ----

/// A `vi.mock` or `jest.mock` factory, of a module the file imports statically, reading a
/// module-level `const`, `let`, `var` or class while it runs. The runner hoists the call above
/// every declaration and the static import runs the factory before them; reads inside functions
/// the factory returns happen later.
fn hoisted_factory(cx: &Cx, call: &CallExpression, out: &mut Vec<Finding>) {
    let Some((factory, _)) = callback_of(call) else { return };
    let span = cx.semantic.nodes().kind(factory).span();
    let scoping = cx.semantic.scoping();
    let root = scoping.root_scope_id();
    let mut reported = BTreeSet::new();
    for node in cx.in_span(span) {
        let AstKind::IdentifierReference(id) = node.kind() else { continue };
        let reference = scoping.get_reference(id.reference_id());
        let Some(symbol) = reference.symbol_id().filter(|_| !reference.is_type()) else { continue };
        if scoping.symbol_scope_id(symbol) != root || cx.enclosing_function(node.id()) != Some(factory) || !reported.insert(symbol) {
            continue;
        }
        let what = match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
            AstKind::VariableDeclarator(d) => {
                let AstKind::VariableDeclaration(declaration) = cx.parent(scoping.symbol_declaration(symbol)).1 else { continue };
                let hoisted = d.init.as_ref().is_some_and(|init| match init.get_inner_expression() {
                    Expression::CallExpression(c) => matches!(callee_chain(&c.callee).as_slice(), ["vi", "hoisted"]),
                    _ => false,
                });
                if hoisted {
                    continue;
                }
                if declaration.kind == oxc_ast::ast::VariableDeclarationKind::Var {
                    "is still `undefined`"
                } else {
                    "is in its temporal dead zone"
                }
            }
            AstKind::Class(_) => "is in its temporal dead zone",
            _ => continue,
        };
        let message = format!("the mock factory is hoisted above `{}`, which {what} when the factory runs", id.name);
        out.push(cx.finding(&EXPORT_OR_HOISTING_BUG_IN_TEST, node.id(), message));
    }
}
