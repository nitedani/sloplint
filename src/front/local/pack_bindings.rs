//! Pack A, bindings and control: one walk over a file's nodes, a rule per arm.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run, pack_rule};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrayExpressionElement, AssignmentExpression, AssignmentOperator, AssignmentTarget, BindingIdentifier, BreakStatement, CallExpression,
    ClassBody, ClassElement, ContinueStatement, Expression, Function, IdentifierReference, IfStatement, LabeledStatement, MethodDefinition,
    MethodDefinitionKind, MethodDefinitionType, ObjectExpression, ObjectMethodKind, ObjectPropertyKind, PropertyDefinitionType,
    PropertyKey, ReturnStatement, Statement, StaticMemberExpression, TSEnumBody, UnaryOperator, VariableDeclarationKind,
};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::symbol::SymbolFlags;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::LazyLock;
use tsrs_vfs::{FS, bundled, osvfs, wrapvfs};

pack_rule!(
    IMMUTABLE_BINDING_REASSIGNMENT,
    "immutable-binding-reassignment",
    Bindings,
    P1,
    Correctness,
    Local,
    "An assignment to a `const`, an import or a class name, in a file the TypeScript checker does not check: it throws at runtime",
    "declare the variable with `let`, or assign a new variable"
);

pack_rule!(
    UNDECLARED_VARIABLE,
    "undeclared-variable",
    Bindings,
    P1,
    Correctness,
    Local,
    "A read of a name no scope declares and no global provides, in a file the checker does not check: a `ReferenceError` at runtime",
    "declare it, import it, or fix the spelling"
);

pack_rule!(
    INVALID_SUPER_USAGE,
    "invalid-super-usage",
    Bindings,
    P1,
    Correctness,
    Local,
    "`this` before `super()` in a derived constructor, `super()` missing or called twice, or `super` outside a method, in a file the checker does not check",
    "call `super()` once, before the first `this`"
);

/// Written out rather than with `pack_rule!`: the checker's `inconsistent-return` names the same path.
pub static MISSING_GETTER_RETURN: Rule = Rule {
    id: "missing-getter-return",
    summary: "A getter with a path that ends without `return`: the property reads as `undefined` there",
    help: "return a value on every path",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &["inconsistent-return"],
    suppressible: true,
    max: None,
    run: Run::Pack(super::Pack::Bindings),
    rewitness: None,
};

pack_rule!(
    INVALID_CONSTRUCTOR_OR_SETTER_RETURN,
    "invalid-constructor-or-setter-return",
    Bindings,
    P1,
    Correctness,
    Local,
    "`return value` in a setter or a constructor, in a file the checker does not check: the value is ignored or replaces the instance",
    "remove the value from the `return`"
);

pack_rule!(
    INVALID_BUILTIN_CALL_OR_NEW,
    "invalid-builtin-call-or-new",
    Bindings,
    P1,
    Correctness,
    Local,
    "`Math()`, `JSON()`, `new Symbol()` or `new BigInt()`, in a file the checker does not check: it throws a `TypeError`",
    "call the namespace's functions, or the function without `new`"
);

pack_rule!(
    DUPLICATE_OBJECT_OR_CLASS_MEMBER,
    "duplicate-object-or-class-member",
    Bindings,
    P1,
    Correctness,
    Local,
    "Two members of one object literal or class with the same key: the later one silently replaces the first",
    "remove or rename one of them"
);

pack_rule!(
    DUPLICATE_ENUM_VALUE,
    "duplicate-enum-value",
    Bindings,
    P1,
    Types,
    Local,
    "Two members of one enum with the same value: a value maps back to one name only",
    "give each member its own value"
);

pack_rule!(
    SHADOWED_RESTRICTED_NAME,
    "shadowed-restricted-name",
    Bindings,
    P1,
    Correctness,
    Local,
    "A variable, parameter or function named `undefined`, `NaN`, `Infinity`, `eval` or `arguments`",
    "rename it"
);

pack_rule!(
    EMPTY_DESTRUCTURING_PATTERN,
    "empty-destructuring-pattern",
    Bindings,
    P2,
    Correctness,
    Local,
    "`const {} = value` or `function f({ a: {} })`: a pattern that binds nothing, usually a default `{ a = {} }` written as a nested pattern",
    "bind the names you need, or write the default with `=`"
);

pack_rule!(
    SPARSE_ARRAY_HOLE,
    "sparse-array-hole",
    Bindings,
    P2,
    Correctness,
    Local,
    "`[a, , b]` or `Array(n).map(f)`: holes that `map`, `forEach` and `filter` skip",
    "write every element, or create filled arrays with `Array.from({ length: n }, f)`"
);

pack_rule!(
    UNEXPECTED_MULTILINE_CALL,
    "unexpected-multiline-call",
    Bindings,
    P1,
    Correctness,
    Local,
    "A line starting with `(` or `` ` `` right after an expression with no semicolon: it calls the previous line's value",
    "end the previous statement with a semicolon"
);

pack_rule!(
    DEPRECATED_JS_CONSTRUCT,
    "deprecated-js-construct",
    Bindings,
    P2,
    Correctness,
    Local,
    "`__proto__`, `arguments.callee`, octal literals or other forms strict mode rejects, in a script",
    "use `Object.getPrototypeOf`, a named function, and `0o` literals"
);

pack_rule!(
    DEBUGGER_STATEMENT,
    "debugger-statement",
    Bindings,
    P1,
    Integrity,
    Local,
    "A `debugger` statement or `page.pause()` left in committed code: it stops execution when a debugger is attached",
    "remove it"
);

pack_rule!(
    SELF_ASSIGNMENT,
    "self-assignment",
    Bindings,
    P1,
    Correctness,
    Local,
    "`x = x` or `obj.a = obj.a`: an assignment that changes nothing, usually a typo for another name",
    "assign the value you meant"
);

pack_rule!(
    ASSIGNMENT_IN_CONDITION,
    "assignment-in-condition",
    Bindings,
    P1,
    Correctness,
    Local,
    "`if (x = y)` with no extra parentheses: an assignment where a comparison was meant",
    "compare with `===`, or wrap an intended assignment in parentheses"
);

pack_rule!(
    TEMPORAL_DEAD_ZONE_READ,
    "temporal-dead-zone-read",
    Bindings,
    P1,
    Correctness,
    Local,
    "A `let`, `const` or `class` read before its declaration runs, or a `case` declaration read from another case: a `ReferenceError`",
    "move the declaration above the read, or wrap the case body in a block"
);

pack_rule!(
    GENERATOR_WITHOUT_YIELD,
    "generator-without-yield",
    Bindings,
    P2,
    Correctness,
    Local,
    "A `function*` with no `yield`: it returns an iterator that is done at once",
    "remove the `*`, or yield the values"
);

pack_rule!(
    VAR_CLOSURE_IN_LOOP,
    "var-closure-in-loop",
    Bindings,
    P1,
    Correctness,
    Local,
    "A closure created in a loop that captures a `var` the loop changes: every closure sees the last value",
    "declare the loop variable with `let`"
);

pack_rule!(
    UNUSED_OR_SHADOWED_LABEL,
    "unused-or-shadowed-label",
    Bindings,
    P2,
    Correctness,
    Local,
    "A label no `break` or `continue` names, or `() => { key: value }`: a body with a labeled statement, not an object",
    "remove the label, or wrap the object in parentheses: `() => ({ key: value })`"
);

pack_rule!(
    EMPTY_CONTROL_BLOCK,
    "empty-control-block",
    Bindings,
    P3,
    Correctness,
    Local,
    "`if (x) {}`, `for (…) {}` or `while (x) {}` with an empty body: the code that belonged there is missing",
    "write the body, or remove the statement"
);

/// The pack's one walk over the file.
pub fn walk(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.semantic.source_type().is_typescript_definition() {
        return;
    }
    let checked = checker_covers(cx);
    let mut seen = Seen::default();
    for node in cx.nodes() {
        let id = node.id();
        match node.kind() {
            AstKind::IdentifierReference(r) => reference(cx, id, r, checked, &mut seen, out),
            AstKind::BindingIdentifier(b) if RESTRICTED.contains(&b.name.as_str()) => restricted(cx, b, out),
            AstKind::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor && !checked => constructor(cx, id, m, out),
            AstKind::Super(_) if !checked => super_outside_constructor(cx, id, out),
            AstKind::ReturnStatement(r) => returned(cx, id, r, checked, &mut seen, out),
            AstKind::Function(f) => function(cx, id, f, &mut seen),
            AstKind::YieldExpression(_) => {
                seen.yields.extend(cx.enclosing_function(id));
            }
            AstKind::NewExpression(n) if !checked => builtin(cx, id, &n.callee, true, out),
            AstKind::CallExpression(c) => call(cx, id, c, checked, out),
            AstKind::ObjectExpression(o) => object_members(cx, o, checked, out),
            AstKind::ClassBody(b) => class_members(cx, b, checked, out),
            AstKind::TSEnumBody(b) => enum_values(cx, b, out),
            AstKind::ObjectPattern(p) if p.properties.is_empty() && p.rest.is_none() => empty_pattern(cx, id, out),
            AstKind::ArrayPattern(p) if p.elements.is_empty() && p.rest.is_none() => empty_pattern(cx, id, out),
            AstKind::ArrayExpression(a) if a.elements.iter().any(|e| matches!(e, ArrayExpressionElement::Elision(_))) => {
                out.push(cx.finding(&SPARSE_ARRAY_HOLE, id, "this array literal has a hole; `map`, `forEach` and `filter` skip it".into()));
            }
            AstKind::TaggedTemplateExpression(t) => {
                if let Some(at) = next_line_start(cx.text(), t.tag.span().end, '`') {
                    out.push(cx.text_finding(&UNEXPECTED_MULTILINE_CALL, at, t.span.end, "`", MULTILINE_TEMPLATE.into()));
                }
            }
            AstKind::StaticMemberExpression(m) => deprecated_member(cx, id, m, out),
            AstKind::NumericLiteral(n) if is_legacy_octal(n.span.source_text(cx.text())) => {
                let message = format!("`{}` is a legacy octal literal, a `SyntaxError` in strict mode", n.span.source_text(cx.text()));
                out.push(cx.finding(&DEPRECATED_JS_CONSTRUCT, id, message));
            }
            AstKind::StringLiteral(s)
                if has_octal_escape(s.span.source_text(cx.text())) && !matches!(cx.parent(id).1, AstKind::JSXAttribute(_)) =>
            {
                let message = "this string has an octal escape, a `SyntaxError` in strict mode".to_string();
                out.push(cx.finding(&DEPRECATED_JS_CONSTRUCT, id, message));
            }
            AstKind::WithStatement(_) => {
                let message = "`with` is a `SyntaxError` in strict mode and makes every name inside it ambiguous".to_string();
                out.push(cx.finding(&DEPRECATED_JS_CONSTRUCT, id, message));
            }
            AstKind::DebuggerStatement(_) => {
                let message = "a `debugger` statement: execution stops here whenever developer tools are open".to_string();
                out.push(cx.finding(&DEBUGGER_STATEMENT, id, message));
            }
            AstKind::AssignmentExpression(a) => self_assignment(cx, id, a, out),
            AstKind::IfStatement(s) => {
                condition(cx, id, &s.test, out);
                empty_if(cx, id, s, out);
            }
            AstKind::WhileStatement(s) => {
                condition(cx, id, &s.test, out);
                if is_empty_block(cx, &s.body) && super::is_pure(cx, &s.test) {
                    out.push(cx.finding(&EMPTY_CONTROL_BLOCK, id, EMPTY_LOOP.into()));
                }
            }
            AstKind::DoWhileStatement(s) => condition(cx, id, &s.test, out),
            AstKind::ForStatement(s) => {
                if let Some(test) = &s.test {
                    condition(cx, id, test, out);
                }
                let pure = |e: &Option<Expression>| e.as_ref().is_none_or(|e| super::is_pure(cx, e));
                if is_empty_block(cx, &s.body) && pure(&s.test) && pure(&s.update) {
                    out.push(cx.finding(&EMPTY_CONTROL_BLOCK, id, EMPTY_LOOP.into()));
                }
            }
            AstKind::ForInStatement(s) if is_empty_block(cx, &s.body) => {
                out.push(cx.finding(&EMPTY_CONTROL_BLOCK, id, EMPTY_LOOP.into()));
            }
            AstKind::ForOfStatement(s) if is_empty_block(cx, &s.body) && super::is_pure(cx, &s.right) => {
                out.push(cx.finding(&EMPTY_CONTROL_BLOCK, id, EMPTY_LOOP.into()));
            }
            AstKind::ConditionalExpression(c) => condition(cx, id, &c.test, out),
            AstKind::LabeledStatement(l) => label(cx, id, l, &mut seen, out),
            AstKind::BreakStatement(BreakStatement { label: Some(l), .. })
            | AstKind::ContinueStatement(ContinueStatement { label: Some(l), .. }) => {
                seen.jumps.push((l.span.start, l.name.as_str()));
            }
            _ => {}
        }
    }
    finish(cx, seen, checked, out);
}

/// What the walk gathers for the rules it judges after the last node.
#[derive(Default)]
struct Seen<'a> {
    getters: Vec<NodeId>,
    returns_value: BTreeSet<NodeId>,
    generators: Vec<NodeId>,
    yields: BTreeSet<NodeId>,
    labels: Vec<(NodeId, oxc_span::Span, &'a str)>,
    jumps: Vec<(u32, &'a str)>,
    /// Each name no scope declares: its first read, and whether every read is `name.property`.
    undeclared: BTreeMap<&'a str, (NodeId, bool)>,
    /// Names the file tests with `typeof`, knowing they may be missing.
    probed: BTreeSet<&'a str>,
    closures: BTreeSet<NodeId>,
}

fn finish<'a>(cx: &Cx<'_, 'a>, seen: Seen<'a>, checked: bool, out: &mut Vec<Finding>) {
    let nodes = cx.semantic.nodes();
    for getter in seen.getters {
        let Some(statements) = super::function_statements(&nodes.kind(getter)) else { continue };
        if !super::can_complete(statements) {
            continue;
        }
        let (method, kind) = cx.parent(getter);
        let name = match kind {
            AstKind::MethodDefinition(m) => super::key_name(&m.key),
            AstKind::ObjectMethodProperty(p) => super::key_name(&p.key),
            _ => None,
        }
        .unwrap_or("…");
        if seen.returns_value.contains(&getter) {
            let message = format!("a path through `get {name}` ends without `return`, so the property reads `undefined` there");
            out.push(cx.finding(&MISSING_GETTER_RETURN, method, message));
        } else if !checked {
            out.push(cx.finding(
                &MISSING_GETTER_RETURN,
                method,
                format!("`get {name}` returns nothing, so the property is always `undefined`"),
            ));
        }
    }
    for generator in seen.generators.into_iter().filter(|g| !seen.yields.contains(g)) {
        let name = cx.function_name(generator).map_or_else(String::new, |n| format!(" `{n}`"));
        let message = format!("the generator{name} never yields, so its iterator is done at once");
        out.push(cx.finding(&GENERATOR_WITHOUT_YIELD, generator, message));
    }
    if !checked {
        for (id, span, name) in seen.labels {
            if !seen.jumps.iter().any(|(at, target)| *target == name && span.start <= *at && *at < span.end) {
                let message = format!("no `break` or `continue` names the label `{name}`");
                out.push(cx.finding(&UNUSED_OR_SHADOWED_LABEL, id, message));
            }
        }
    }
    // A classic script shares one global scope with every other script of its page or worker.
    let script = cx.semantic.nodes().program().source_type.is_script()
        && !["require", "module", "exports"].iter().any(|n| seen.undeclared.contains_key(n));
    if seen.undeclared.is_empty() || script || cx.nodes().any(|n| matches!(n.kind(), AstKind::WithStatement(_))) {
        return;
    }
    let declared = comment_globals(cx);
    for (name, (id, namespace)) in seen.undeclared {
        let test_global = cx.is_test() && TEST_GLOBALS.contains(&name);
        // A name read only as `name.property` is a host's namespace, such as `chrome` in an extension.
        if namespace
            || seen.probed.contains(name)
            || LIB_GLOBALS.contains(name)
            || RUNTIME_GLOBALS.contains(&name)
            || test_global
            || declared.contains(name)
        {
            continue;
        }
        let message = format!("no scope declares `{name}` and no global provides it, so reading it throws a `ReferenceError`");
        out.push(cx.finding(&UNDECLARED_VARIABLE, id, message));
    }
}

const MULTILINE_TEMPLATE: &str =
    "this line starts with a template literal, so it tags the expression on the line before; a semicolon is missing";
const EMPTY_LOOP: &str = "this loop's body is empty and its header changes nothing, so the loop either does nothing or never ends";

/// Whether the TypeScript checker reports this file's errors: TypeScript, or JavaScript under
/// `// @ts-check`, and neither under `// @ts-nocheck`. A tsconfig's `checkJs` is not visible here.
pub(super) fn checker_covers(cx: &Cx) -> bool {
    let program = cx.semantic.nodes().program();
    let directive = program.directives.first().map(|d| d.span.start);
    let first = directive.into_iter().chain(program.body.first().map(|s| s.span().start)).min().unwrap_or(u32::MAX);
    let pragma = |name: &str| {
        cx.comments().any(|(comment, body)| {
            comment.span.end <= first && body.trim_start_matches(|c: char| c == '*' || c.is_whitespace()).starts_with(name)
        })
    };
    !pragma("@ts-nocheck") && (cx.semantic.source_type().is_typescript() || pragma("@ts-check"))
}

/// The name an expression reads when it is an identifier no scope of the file declares.
pub(super) fn global<'a>(cx: &Cx, e: &Expression<'a>) -> Option<&'a str> {
    let Expression::Identifier(id) = e.get_inner_expression() else { return None };
    let scoping = cx.semantic.scoping();
    id.reference_id.get().is_none_or(|r| scoping.get_reference(r).symbol_id().is_none()).then(|| id.name.as_str())
}

/// The value names of every bundled TypeScript `lib.*.d.ts`: what `tsc` accepts as a global.
static LIB_GLOBALS: LazyLock<HashSet<String>> = LazyLock::new(|| {
    let fs = bundled::wrap_fs(wrapvfs::wrap(osvfs::fs(), wrapvfs::Replacements::default()));
    let dir = bundled::lib_path();
    let mut names = HashSet::new();
    for file in fs.get_accessible_entries(&dir).files {
        let Some(text) = fs.read_file(&format!("{dir}/{file}")) else { continue };
        for line in text.lines() {
            let declared = ["declare var ", "declare let ", "declare const ", "declare function ", "declare namespace ", "declare class "]
                .iter()
                .find_map(|prefix| line.strip_prefix(prefix));
            if let Some(rest) = declared {
                names.insert(rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '$').collect());
            }
        }
    }
    names
});

/// Globals of the runtimes JavaScript runs on that no `lib.*.d.ts` declares.
const RUNTIME_GLOBALS: &[&str] = &[
    "undefined",
    "globalThis",
    "process",
    "Buffer",
    "require",
    "module",
    "exports",
    "__dirname",
    "__filename",
    "global",
    "setImmediate",
    "clearImmediate",
    "Bun",
    "Deno",
];

const TEST_GLOBALS: &[&str] =
    &["describe", "it", "test", "expect", "beforeEach", "afterEach", "beforeAll", "afterAll", "jest", "vi", "suite"];

/// Names a `/* global a, b */` comment declares.
fn comment_globals<'a>(cx: &Cx<'_, 'a>) -> BTreeSet<&'a str> {
    let mut names = BTreeSet::new();
    for (_, body) in cx.comments() {
        let body = body.trim();
        let Some(list) = body.strip_prefix("global ").or_else(|| body.strip_prefix("globals ")) else { continue };
        names.extend(list.split([',', ' ', '\n', '\t']).map(|n| n.split(':').next().unwrap_or("").trim()).filter(|n| !n.is_empty()));
    }
    names
}

const RESTRICTED: &[&str] = &["undefined", "NaN", "Infinity", "eval", "arguments"];

fn reference<'a>(cx: &Cx<'_, 'a>, id: NodeId, r: &IdentifierReference<'a>, checked: bool, seen: &mut Seen<'a>, out: &mut Vec<Finding>) {
    let Some(reference_id) = r.reference_id.get() else { return };
    let scoping = cx.semantic.scoping();
    let reference = scoping.get_reference(reference_id);
    if reference.is_type() || reference.flags().is_value_as_type() {
        return;
    }
    let name = r.name.as_str();
    let Some(symbol) = reference.symbol_id() else {
        let is_typeof = matches!(cx.parent(id).1, AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Typeof);
        let arguments = name == "arguments" && cx.ancestors(id).any(|(_, k)| matches!(k, AstKind::Function(_)));
        if is_typeof {
            seen.probed.insert(name);
        } else if !checked && reference.is_read() && !arguments {
            let namespace = matches!(cx.parent(id).1, AstKind::StaticMemberExpression(m) if m.object.span() == r.span);
            seen.undeclared.entry(name).and_modify(|(_, all)| *all &= namespace).or_insert((id, namespace));
        }
        return;
    };
    let flags = scoping.symbol_flags(symbol);
    let declaration = scoping.symbol_declaration(symbol);
    if reference.is_write() && !checked {
        let own_class = flags.is_class() && cx.semantic.nodes().kind(declaration).span().contains_inclusive(r.span);
        let what = if flags.is_import() {
            Some("an import")
        } else if flags.is_const_variable() {
            Some("a `const`")
        } else {
            own_class.then_some("its class's own name inside the class")
        };
        if let Some(what) = what {
            let message = format!("`{name}` is {what}, so assigning it throws a `TypeError`");
            out.push(cx.finding(&IMMUTABLE_BINDING_REASSIGNMENT, cx.parent(id).0, message));
        }
    }
    if flags.intersects(SymbolFlags::BlockScopedVariable | SymbolFlags::Class) {
        temporal_dead_zone(cx, id, r, declaration, checked, out);
    }
    if flags.contains(SymbolFlags::FunctionScopedVariable) {
        loop_closure(cx, id, name, declaration, seen, out);
    }
}

/// A read of a `let`, `const` or `class` that runs before its declaration has.
fn temporal_dead_zone(cx: &Cx, id: NodeId, r: &IdentifierReference, declaration: NodeId, checked: bool, out: &mut Vec<Finding>) {
    let nodes = cx.semantic.nodes();
    let (statement, keyword, declared_by) = match (nodes.kind(declaration), cx.parent(declaration)) {
        (AstKind::VariableDeclarator(d), (list, AstKind::VariableDeclaration(v))) if !v.declare => (list, v.kind.as_str(), d.span.end),
        (AstKind::Class(c), _) if c.is_declaration() && !c.declare => (declaration, "class", c.span.start),
        _ => return,
    };
    let before = r.span.start < declared_by;
    // A declaration directly in one `case` is in its dead zone when control enters through another.
    let case = match cx.parent(statement) {
        (case, AstKind::SwitchCase(_)) if !before => Some(case),
        _ => None,
    };
    if (before && checked) || (!before && case.is_none()) {
        return;
    }
    if cx.enclosing_function(id) != cx.enclosing_function(declaration) || matches!(cx.parent(id).1, AstKind::ExportSpecifier(_)) {
        return;
    }
    // An instance field's initializer runs when an instance is made, after the declaration.
    let deferred = cx
        .ancestors(id)
        .take_while(|(a, _)| !cx.within(declaration, nodes.kind(*a).span()))
        .any(|(_, k)| matches!(k, AstKind::PropertyDefinition(p) if !p.r#static) || matches!(k, AstKind::AccessorProperty(_)));
    if deferred {
        return;
    }
    let name = r.name.as_str();
    let line = cx.span(declared_by, declared_by).line;
    let Some(case) = case else {
        let message = format!("`{name}` is used before its `{keyword}` declaration on line {line} runs, which throws a `ReferenceError`");
        out.push(cx.finding(&TEMPORAL_DEAD_ZONE_READ, id, message));
        return;
    };
    let switch = nodes.parent_id(case);
    let other = cx.ancestors(id).find(|(a, k)| matches!(k, AstKind::SwitchCase(_)) && nodes.parent_id(*a) == switch);
    if other.is_some_and(|(a, _)| a != case) {
        let message = format!(
            "`{name}` is declared in another `case` on line {line}; entering this case skips the declaration, so using it throws a `ReferenceError`"
        );
        out.push(cx.finding(&TEMPORAL_DEAD_ZONE_READ, id, message));
    }
}

/// Callees that run a function after the current iteration of a loop has moved on.
const DEFERRING: &[&str] = &[
    "setTimeout",
    "setInterval",
    "setImmediate",
    "queueMicrotask",
    "requestAnimationFrame",
    "requestIdleCallback",
    "addEventListener",
    "then",
    "catch",
    "finally",
    "on",
    "once",
    "push",
    "unshift",
    "set",
];

/// A closure created in a loop, kept to run later, that reads the loop head's `var`.
fn loop_closure(cx: &Cx, id: NodeId, name: &str, declaration: NodeId, seen: &mut Seen, out: &mut Vec<Finding>) {
    let (list, AstKind::VariableDeclaration(v)) = cx.parent(declaration) else { return };
    if v.kind != VariableDeclarationKind::Var {
        return;
    }
    let (head, body) = match cx.parent(list) {
        (head, AstKind::ForStatement(f)) => (head, f.body.span()),
        (head, AstKind::ForInStatement(f)) => (head, f.body.span()),
        (head, AstKind::ForOfStatement(f)) => (head, f.body.span()),
        _ => return,
    };
    let Some(closure) = cx.enclosing_function(id) else { return };
    if !cx.within(closure, body) || cx.enclosing_function(closure) != cx.enclosing_function(head) || !seen.closures.insert(closure) {
        return;
    }
    let span = cx.semantic.nodes().kind(closure).span();
    let kept = match cx.parent(closure).1 {
        AstKind::CallExpression(c) if c.arguments.iter().any(|a| a.span() == span) => {
            super::callee_name(&c.callee).filter(|n| DEFERRING.contains(n)).map(|n| format!("the callback given to `{n}`"))
        }
        AstKind::AssignmentExpression(a) if a.right.span() == span => Some("the stored function".to_string()),
        _ => None,
    };
    if let Some(kept) = kept {
        let message = format!("`{name}` is the loop's `var`; {kept} runs after the loop moves on and sees only its last value");
        out.push(cx.finding(&VAR_CLOSURE_IN_LOOP, closure, message));
    }
}

fn restricted(cx: &Cx, b: &BindingIdentifier, out: &mut Vec<Finding>) {
    let Some(symbol) = b.symbol_id.get() else { return };
    let scoping = cx.semantic.scoping();
    if !scoping.symbol_flags(symbol).is_value() {
        return;
    }
    let message = format!("`{}` is declared here, hiding the built-in of that name in this scope", b.name);
    out.push(cx.finding(&SHADOWED_RESTRICTED_NAME, scoping.symbol_declaration(symbol), message));
}

/// A derived class's constructor: `this` before `super()`, `super()` missing or called twice.
fn constructor(cx: &Cx, id: NodeId, m: &MethodDefinition, out: &mut Vec<Finding>) {
    let derived = cx.ancestors(id).find_map(|(_, k)| match k {
        AstKind::Class(c) => {
            Some(c.heritage.as_ref().is_some_and(|h| !matches!(h.expression.get_inner_expression(), Expression::NullLiteral(_))))
        }
        _ => None,
    });
    let Some(body) = &m.value.body else { return };
    if derived != Some(true) {
        return;
    }
    let function = m.value.node_id.get();
    let nodes = cx.semantic.nodes();
    let (mut calls, mut thises, mut returns) = (Vec::new(), Vec::new(), false);
    for index in function.index() + 1..nodes.len() {
        let node = NodeId::from_usize(index);
        let span = nodes.kind(node).span();
        if span.start >= body.span.end {
            break;
        }
        if span.start < body.span.start {
            continue;
        }
        let own = || cx.enclosing_function(node) == Some(function);
        match nodes.kind(node) {
            AstKind::CallExpression(c) if matches!(c.callee, Expression::Super(_)) && this_function(cx, node) == Some(function) => {
                let top = matches!(cx.parent(node).1, AstKind::ExpressionStatement(_))
                    && nodes.parent_id(cx.parent(node).0) == body.node_id.get();
                calls.push((node, c.span, top));
            }
            AstKind::ThisExpression(t) if own() => thises.push((node, t.span)),
            AstKind::Super(s) if own() && !matches!(cx.parent(node).1, AstKind::CallExpression(_)) => thises.push((node, s.span)),
            AstKind::ReturnStatement(_) if own() => returns = true,
            _ => {}
        }
    }
    let Some(first) = calls.iter().map(|(_, span, _)| *span).min_by_key(|s| s.start) else {
        if !returns {
            let message = "this constructor of a derived class never calls `super()`, so `new` throws a `ReferenceError`".to_string();
            out.push(cx.finding(&INVALID_SUPER_USAGE, id, message));
        }
        return;
    };
    if let Some((node, _)) = thises.iter().find(|(_, span)| span.start < first.end) {
        let message = "`this` is used before `super()` has run, which throws a `ReferenceError`".to_string();
        out.push(cx.finding(&INVALID_SUPER_USAGE, *node, message));
    }
    if let Some((node, _, _)) = calls.iter().filter(|(_, _, top)| *top).nth(1) {
        out.push(cx.finding(&INVALID_SUPER_USAGE, *node, "`super()` runs a second time here, which throws a `ReferenceError`".into()));
    }
}

/// The function whose `this` an expression at `node` sees: the nearest one that is not an arrow.
fn this_function(cx: &Cx, node: NodeId) -> Option<NodeId> {
    cx.ancestors(node).find(|(_, k)| matches!(k, AstKind::Function(_))).map(|(id, _)| id)
}

/// `super()` anywhere but a derived class's constructor.
fn super_outside_constructor(cx: &Cx, id: NodeId, out: &mut Vec<Finding>) {
    let (call, AstKind::CallExpression(_)) = cx.parent(id) else { return };
    let in_derived_constructor = this_function(cx, id).is_some_and(|f| match cx.parent(f) {
        (method, AstKind::MethodDefinition(m)) if m.kind == MethodDefinitionKind::Constructor => cx.ancestors(method).any(|(_, k)| {
            matches!(k, AstKind::Class(c) if c.heritage.as_ref().is_some_and(|h| !matches!(h.expression.get_inner_expression(), Expression::NullLiteral(_))))
        }),
        _ => false,
    });
    if !in_derived_constructor {
        let message = "`super()` outside the constructor of a class that `extends` another is a `SyntaxError`".to_string();
        out.push(cx.finding(&INVALID_SUPER_USAGE, call, message));
    }
}

fn returned(cx: &Cx, id: NodeId, r: &ReturnStatement, checked: bool, seen: &mut Seen, out: &mut Vec<Finding>) {
    let Some(argument) = &r.argument else { return };
    let Some(function) = cx.enclosing_function(id) else { return };
    seen.returns_value.insert(function);
    if checked || matches!(argument.get_inner_expression(), Expression::Identifier(i) if i.name == "undefined") {
        return;
    }
    let message = match cx.parent(function).1 {
        AstKind::MethodDefinition(m) if m.kind == MethodDefinitionKind::Set => "a setter's return value is ignored",
        AstKind::ObjectMethodProperty(p) if p.kind == ObjectMethodKind::Set => "a setter's return value is ignored",
        AstKind::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor && is_primitive(argument) => {
            "a constructor's returned primitive is ignored: `new` gives the instance"
        }
        _ => return,
    };
    out.push(cx.finding(&INVALID_CONSTRUCTOR_OR_SETTER_RETURN, id, message.into()));
}

fn is_primitive(e: &Expression) -> bool {
    matches!(
        e.get_inner_expression(),
        Expression::NumericLiteral(_)
            | Expression::StringLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::NullLiteral(_)
            | Expression::BigIntLiteral(_)
            | Expression::TemplateLiteral(_)
    )
}

fn function(cx: &Cx, id: NodeId, f: &Function, seen: &mut Seen) {
    let Some(body) = &f.body else { return };
    if f.generator && !body.statements.is_empty() {
        seen.generators.push(id);
    }
    match cx.parent(id).1 {
        AstKind::MethodDefinition(m) if m.kind == MethodDefinitionKind::Get => seen.getters.push(id),
        AstKind::ObjectMethodProperty(p) if p.kind == ObjectMethodKind::Get => seen.getters.push(id),
        _ => {}
    }
}

/// Namespaces that are not functions, and functions that are not constructors.
fn builtin(cx: &Cx, id: NodeId, callee: &Expression, new: bool, out: &mut Vec<Finding>) {
    let Some(name) = global(cx, callee) else { return };
    let message = match name {
        "Math" | "JSON" | "Reflect" | "Atomics" | "Intl" if new => {
            format!("`{name}` is a namespace, not a constructor, so `new {name}` throws a `TypeError`")
        }
        "Math" | "JSON" | "Reflect" | "Atomics" | "Intl" => {
            format!("`{name}` is a namespace, not a function, so `{name}()` throws a `TypeError`")
        }
        "Symbol" | "BigInt" if new => format!("`{name}` is not a constructor, so `new {name}()` throws a `TypeError`; call `{name}()`"),
        _ => return,
    };
    out.push(cx.finding(&INVALID_BUILTIN_CALL_OR_NEW, id, message));
}

/// Methods that skip an array's holes.
const HOLE_SKIPPING: &[&str] = &["map", "forEach", "filter", "some", "every", "reduce", "reduceRight", "flatMap"];

fn call(cx: &Cx, id: NodeId, c: &CallExpression, checked: bool, out: &mut Vec<Finding>) {
    if !checked {
        builtin(cx, id, &c.callee, false, out);
    }
    let callee_end = c.type_arguments.as_ref().map_or_else(|| c.callee.span().end, |t| t.span.end);
    if let Some(at) = next_line_start(cx.text(), callee_end, '(').filter(|_| !c.optional) {
        let message = "this line starts with `(`, so it calls the expression on the line before; a semicolon is missing".to_string();
        out.push(cx.text_finding(&UNEXPECTED_MULTILINE_CALL, at, c.span.end, "(", message));
    }
    let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { return };
    let method = m.property.name.as_str();
    if method == "pause"
        && c.arguments.is_empty()
        && cx.is_test()
        && matches!(m.object.get_inner_expression(), Expression::Identifier(p) if p.name == "page")
    {
        let message = "`page.pause()` stops the test and waits for the Playwright inspector".to_string();
        out.push(cx.finding(&DEBUGGER_STATEMENT, id, message));
    }
    if HOLE_SKIPPING.contains(&method) && is_array_of_length(cx, &m.object) {
        let message = format!("`Array(n)` holds `n` holes and `.{method}` skips them, so the callback never runs");
        out.push(cx.finding(&SPARSE_ARRAY_HOLE, id, message));
    }
}

/// `Array(n)` or `new Array(n)` with a length, which makes an array of holes.
fn is_array_of_length(cx: &Cx, e: &Expression) -> bool {
    let (callee, arguments) = match e.get_inner_expression() {
        Expression::CallExpression(c) => (&c.callee, &c.arguments),
        Expression::NewExpression(n) => (&n.callee, &n.arguments),
        _ => return false,
    };
    global(cx, callee) == Some("Array")
        && arguments.len() == 1
        && matches!(
            arguments[0].as_expression().map(Expression::get_inner_expression),
            Some(Expression::NumericLiteral(_) | Expression::Identifier(_))
        )
}

/// Where the text after `from` goes on with `expected`, when comments and whitespace with a line break come first.
fn next_line_start(text: &str, from: u32, expected: char) -> Option<u32> {
    let mut rest = &text[from as usize..];
    let mut line_break = false;
    loop {
        let trimmed = rest.trim_start();
        line_break |= rest[..rest.len() - trimmed.len()].contains('\n');
        rest = trimmed;
        if let Some(comment) = rest.strip_prefix("//") {
            rest = &comment[comment.find('\n').unwrap_or(comment.len())..];
        } else if let Some(comment) = rest.strip_prefix("/*") {
            let end = comment.find("*/").map_or(comment.len(), |i| i + 2);
            line_break |= comment[..end].contains('\n');
            rest = &comment[end..];
        } else {
            return (line_break && rest.starts_with(expected)).then(|| (text.len() - rest.len()) as u32);
        }
    }
}

/// A property key's value when the code fixes it, and whether it is written in brackets.
fn constant_key(key: &PropertyKey) -> Option<(String, bool)> {
    match key {
        PropertyKey::StaticIdentifier(id) if id.name != "__proto__" => Some((id.name.to_string(), false)),
        PropertyKey::StaticStringLiteral(s) => s.value.as_str().filter(|v| *v != "__proto__").map(|v| (v.to_string(), false)),
        PropertyKey::StaticNumericLiteral(n) => Some((number_key(n.value), false)),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(|v| (v.to_string(), true)),
        PropertyKey::NumericLiteral(n) => Some((number_key(n.value), true)),
        PropertyKey::TemplateLiteral(t) if t.expressions.is_empty() => {
            t.quasis.first().and_then(|q| q.value.cooked?.as_str()).map(|c| (c.to_string(), true))
        }
        _ => None,
    }
}

/// A number as JavaScript spells it when it becomes a property key.
fn number_key(value: f64) -> String {
    if value.fract() == 0.0 && value.abs() < 1e21 { format!("{value:.0}") } else { value.to_string() }
}

#[derive(Clone, Copy, PartialEq)]
enum Member {
    Value,
    Get,
    Set,
}

/// Reports each member that redefines an earlier one of the same key. Two literal keys are a
/// TypeScript error already, so a checked file gets only the pairs written with a computed key.
fn report_duplicates<'k>(
    cx: &Cx,
    members: impl Iterator<Item = (NodeId, &'k PropertyKey<'k>, Member, bool)>,
    checked: bool,
    out: &mut Vec<Finding>,
) {
    let mut seen: Vec<(String, bool, Member, bool, NodeId)> = Vec::new();
    // Per key: the first definition overwritten, how many times it is defined again, and the last one.
    let mut repeated: Vec<(String, bool, NodeId, usize, NodeId)> = Vec::new();
    for (id, key, member, is_static) in members {
        let Some((key, computed)) = constant_key(key) else { continue };
        let clash = seen
            .iter()
            .find(|(k, s, m, _, _)| *k == key && *s == is_static && (*m == member || *m == Member::Value || member == Member::Value));
        if let Some((_, _, _, earlier_computed, earlier)) = clash
            && (!checked || computed || *earlier_computed)
        {
            match repeated.iter_mut().find(|(k, s, ..)| *k == key && *s == is_static) {
                Some((.., count, last)) => (*count, *last) = (*count + 1, id),
                None => repeated.push((key.clone(), is_static, *earlier, 1, id)),
            }
        }
        seen.push((key, is_static, member, computed, id));
    }
    for (key, _, first, again, last) in repeated {
        let line = cx.span(cx.semantic.nodes().kind(first).span().start, 0).line;
        let message = match again {
            1 => format!("`{key}` is defined again here, so the definition on line {line} is overwritten"),
            n => format!(
                "`{key}` is defined {} times, so only this last one counts and the {n} before it, from line {line}, are overwritten",
                n + 1
            ),
        };
        out.push(cx.finding(&DUPLICATE_OBJECT_OR_CLASS_MEMBER, last, message));
    }
}

fn object_members(cx: &Cx, o: &ObjectExpression, checked: bool, out: &mut Vec<Finding>) {
    let members = o.properties.iter().filter_map(|p| match p {
        ObjectPropertyKind::ObjectProperty(p) => Some((p.node_id.get(), &p.key, Member::Value, false)),
        ObjectPropertyKind::MethodProperty(m) => {
            let member = match m.kind {
                ObjectMethodKind::Method => Member::Value,
                ObjectMethodKind::Get => Member::Get,
                ObjectMethodKind::Set => Member::Set,
            };
            Some((m.node_id.get(), &m.key, member, false))
        }
        ObjectPropertyKind::SpreadProperty(_) => None,
    });
    report_duplicates(cx, members, checked, out);
}

fn class_members(cx: &Cx, body: &ClassBody, checked: bool, out: &mut Vec<Finding>) {
    let members = body.body.iter().filter_map(|e| match e {
        ClassElement::MethodDefinition(m) if m.value.body.is_some() && m.r#type == MethodDefinitionType::MethodDefinition => {
            let member = match m.kind {
                MethodDefinitionKind::Constructor => return None,
                MethodDefinitionKind::Method => Member::Value,
                MethodDefinitionKind::Get => Member::Get,
                MethodDefinitionKind::Set => Member::Set,
            };
            Some((m.node_id.get(), &m.key, member, m.r#static))
        }
        ClassElement::PropertyDefinition(p) if !p.declare && p.r#type == PropertyDefinitionType::PropertyDefinition => {
            Some((p.node_id.get(), &p.key, Member::Value, p.r#static))
        }
        _ => None,
    });
    report_duplicates(cx, members, checked, out);
}

#[derive(PartialEq)]
enum EnumValue<'a> {
    Number(f64),
    Text(&'a str),
}

fn enum_values(cx: &Cx, body: &TSEnumBody, out: &mut Vec<Finding>) {
    let mut next = Some(0.0);
    let mut seen: Vec<(EnumValue, &str)> = Vec::new();
    for member in &body.members {
        let value = match &member.initializer {
            None => next.map(EnumValue::Number),
            Some(e) => match e.get_inner_expression() {
                Expression::NumericLiteral(n) => Some(EnumValue::Number(n.value)),
                Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => match u.argument.get_inner_expression() {
                    Expression::NumericLiteral(n) => Some(EnumValue::Number(-n.value)),
                    _ => None,
                },
                Expression::StringLiteral(s) => s.value.as_str().map(EnumValue::Text),
                _ => None,
            },
        };
        next = match value {
            Some(EnumValue::Number(n)) => Some(n + 1.0),
            _ => None,
        };
        let (Some(value), Some(name)) = (value, member.id.static_name().as_str()) else { continue };
        if let Some((_, earlier)) = seen.iter().find(|(v, _)| *v == value) {
            let shown = match value {
                EnumValue::Number(n) => number_key(n),
                EnumValue::Text(t) => format!("'{t}'"),
            };
            let message = format!("`{name}` has the value `{shown}` that `{earlier}` has, so a value cannot tell them apart");
            out.push(cx.finding(&DUPLICATE_ENUM_VALUE, member.node_id.get(), message));
        } else {
            seen.push((value, name));
        }
    }
}

/// `const {} = value`, or a nested pattern that binds nothing; a whole parameter `{}` is the signature's choice.
fn empty_pattern(cx: &Cx, id: NodeId, out: &mut Vec<Finding>) {
    let (mut at, mut parent) = cx.parent(id);
    if let AstKind::AssignmentPattern(_) = parent {
        (at, parent) = cx.parent(at);
    }
    if let AstKind::BindingRestElement(_) = parent {
        (_, parent) = cx.parent(at);
    }
    if matches!(
        parent,
        AstKind::FormalParameter(_) | AstKind::FormalParameterRest(_) | AstKind::FormalParameters(_) | AstKind::CatchParameter(_)
    ) {
        return;
    }
    out.push(cx.finding(&EMPTY_DESTRUCTURING_PATTERN, id, "this destructuring pattern binds nothing".into()));
}

fn deprecated_member(cx: &Cx, id: NodeId, m: &StaticMemberExpression, out: &mut Vec<Finding>) {
    let message = match m.property.name.as_str() {
        "__proto__" => "`__proto__` is deprecated; use `Object.getPrototypeOf` or `Object.setPrototypeOf`",
        "callee" if global(cx, &m.object) == Some("arguments") => {
            "`arguments.callee` throws a `TypeError` in strict mode; call the function by its name"
        }
        _ => return,
    };
    out.push(cx.finding(&DEPRECATED_JS_CONSTRUCT, id, message.into()));
}

/// `0777` or `09`: a number literal with a leading zero, which strict mode rejects.
fn is_legacy_octal(raw: &str) -> bool {
    raw.len() > 1 && raw.starts_with('0') && raw.bytes().all(|b| b.is_ascii_digit())
}

/// `'\012'` or `'\1'`: an escape strict mode rejects.
fn has_octal_escape(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            match (bytes.get(i + 1), bytes.get(i + 2)) {
                (Some(b'1'..=b'7'), _) => return true,
                (Some(b'0'), Some(b'0'..=b'9')) => return true,
                _ => i += 1,
            }
        }
        i += 1;
    }
    false
}

fn self_assignment(cx: &Cx, id: NodeId, a: &AssignmentExpression, out: &mut Vec<Finding>) {
    if a.operator != AssignmentOperator::Assign {
        return;
    }
    let right = a.right.get_inner_expression();
    let same = match (&a.left, right) {
        (AssignmentTarget::AssignmentTargetIdentifier(l), Expression::Identifier(r)) => {
            let scoping = cx.semantic.scoping();
            let symbol = |r: &IdentifierReference| r.reference_id.get().and_then(|id| scoping.get_reference(id).symbol_id());
            l.name == r.name && symbol(l) == symbol(r)
        }
        // `this.a = this.a`, usually `this.a = a` mistyped; other objects' setters may reload on purpose.
        (AssignmentTarget::StaticMemberExpression(l), Expression::StaticMemberExpression(r)) => {
            matches!(l.object, Expression::ThisExpression(_))
                && matches!(r.object, Expression::ThisExpression(_))
                && l.property.name == r.property.name
        }
        _ => false,
    };
    if same {
        let text = right.span().source_text(cx.text());
        out.push(cx.finding(&SELF_ASSIGNMENT, id, format!("`{text}` is assigned to itself, which changes nothing")));
    }
}

/// `if (x = y)`: an unparenthesized `=` of a value that is not a call's result.
fn condition(cx: &Cx, id: NodeId, test: &Expression, out: &mut Vec<Finding>) {
    let Expression::AssignmentExpression(a) = test else { return };
    let captured = matches!(
        a.right.get_inner_expression(),
        Expression::CallExpression(_)
            | Expression::NewExpression(_)
            | Expression::AwaitExpression(_)
            | Expression::YieldExpression(_)
            | Expression::ChainExpression(_)
            | Expression::TaggedTemplateExpression(_)
            | Expression::ImportExpression(_)
    );
    if a.operator == AssignmentOperator::Assign && !captured {
        let message = "`=` assigns inside this condition, where `===` compares".to_string();
        out.push(cx.finding(&ASSIGNMENT_IN_CONDITION, id, message));
    }
}

/// A `{}` with nothing between its braces, not even a comment.
fn is_empty_block(cx: &Cx, s: &Statement) -> bool {
    let Statement::BlockStatement(b) = s else { return false };
    b.body.is_empty() && cx.text()[b.span.start as usize + 1..b.span.end as usize - 1].trim().is_empty()
}

fn empty_if(cx: &Cx, id: NodeId, s: &IfStatement, out: &mut Vec<Finding>) {
    if s.alternate.is_none() && is_empty_block(cx, &s.consequent) {
        out.push(cx.finding(&EMPTY_CONTROL_BLOCK, id, "this `if` has an empty body and no `else`, so it does nothing".into()));
    }
    if let Some(alternate @ Statement::BlockStatement(b)) = &s.alternate
        && is_empty_block(cx, alternate)
    {
        out.push(cx.finding(&EMPTY_CONTROL_BLOCK, b.node_id.get(), "this `else` block is empty".into()));
    }
}

fn label<'a>(cx: &Cx<'_, 'a>, id: NodeId, l: &LabeledStatement<'a>, seen: &mut Seen<'a>, out: &mut Vec<Finding>) {
    let (body, AstKind::FunctionBody(statements)) = cx.parent(id) else {
        seen.labels.push((id, l.span, l.label.name.as_str()));
        return;
    };
    let arrow = matches!(cx.parent(body).1, AstKind::ArrowFunctionExpression(_));
    if arrow && statements.statements.len() == 1 && matches!(l.body, Statement::ExpressionStatement(_)) {
        let message = format!("`{{ {}: … }}` is a block with a label, not an object; the arrow returns `undefined`", l.label.name);
        out.push(cx.finding(&UNUSED_OR_SHADOWED_LABEL, id, message));
    } else {
        seen.labels.push((id, l.span, l.label.name.as_str()));
    }
}
