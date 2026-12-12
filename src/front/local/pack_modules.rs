//! Pack C, types and modules, the rules one file's syntax decides: one walk over its nodes, a rule
//! per arm. The rules that need the linked modules are in `rules::pack_modules`.

use super::{Cx, key_name};
use crate::finding::Finding;
use crate::model::{FileKind, Profile, RepoPath};
use crate::rules::{Category, Lane, Priority, Rule, Run, pack_rule};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, AssignmentExpression, AssignmentOperator, AssignmentTarget, CallExpression, Class, ClassElement,
    Expression, ObjectPropertyKind, PropertyKey, Statement, TSAccessibility, TSInterfaceDeclaration, TSSignature,
};
use oxc_semantic::{NodeId, ScopeId, SymbolId};
use oxc_span::{GetSpan, Span};
use oxc_syntax::operator::LogicalOperator;
use std::collections::BTreeSet;

pack_rule!(
    UNSAFE_DECLARATION_MERGING,
    "unsafe-declaration-merging",
    Modules,
    P1,
    Types,
    Shape,
    "An interface and a class with the same name: the interface's members are assumed on instances the class never initializes",
    "rename the interface, or declare the members on the class"
);

pack_rule!(
    NON_NULL_ASSERTED_CHAIN_OR_COALESCE,
    "non-null-asserted-chain-or-coalesce",
    Modules,
    P1,
    Types,
    Local,
    "`a?.b!` or `(x ?? y)!`: a `!` that asserts away the `undefined` the chain or the default was written to handle",
    "handle the `undefined`, or drop the `?.`"
);

/// Checks libraries only: an app compiles its own enums.
pub static CONST_ENUM_HAZARD: Rule = Rule {
    id: "const-enum-hazard",
    summary: "An exported `const enum`: under `isolatedModules` and other compilers its members are not inlined and the import fails at runtime",
    help: "use a plain `enum` or an `as const` object",
    profile: Some(Profile::Library),
    priority: Priority::P2,
    category: Category::Types,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Pack(super::Pack::Modules),
    rewitness: None,
};

pack_rule!(
    UNUSED_PRIVATE_CLASS_MEMBER,
    "unused-private-class-member",
    Modules,
    P3,
    Architecture,
    Local,
    "A `#private` or `private` field or method that nothing in the class reads",
    "remove it, or use it"
);

pack_rule!(
    UNBOUND_THIS_IN_FUNCTION,
    "unbound-this-in-function",
    Modules,
    P1,
    Correctness,
    Local,
    "`this` inside a plain function that is not a method, in a file the checker does not check: `undefined` in strict code",
    "use an arrow function, or take the value as a parameter"
);

/// Checks libraries only: a program may end itself.
pub static LIBRARY_PROCESS_EXIT: Rule = Rule {
    id: "library-process-exit",
    summary: "`process.exit()` in a library: it kills the program that imported it",
    help: "throw an error and let the program decide",
    profile: Some(Profile::Library),
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Pack(super::Pack::Modules),
    rewitness: None,
};

pack_rule!(
    ACCUMULATING_SPREAD_IN_LOOP,
    "accumulating-spread-in-loop",
    Modules,
    P2,
    Readability,
    Local,
    "`acc = { ...acc, [k]: v }` or `acc = [...acc, x]` in a loop or `reduce`: each step copies everything so far, quadratic time",
    "push or assign into one object or array"
);

/// Whether the TypeScript checker leaves this file's errors unreported: JavaScript without a
/// leading `@ts-check`, and any file with a leading `@ts-nocheck`. A tsconfig `checkJs` is not seen.
pub fn checker_skips(path: &RepoPath, text: &str) -> bool {
    let extension = path.file_name().rsplit_once('.').map_or("", |(_, e)| e);
    let javascript = matches!(extension, "js" | "jsx" | "mjs" | "cjs");
    leading_directive(text, "@ts-nocheck") || javascript && !leading_directive(text, "@ts-check")
}

/// Whether a comment before the first statement starts with `directive`.
fn leading_directive(text: &str, directive: &str) -> bool {
    let mut rest = text.trim_start_matches('\u{FEFF}');
    if rest.starts_with("#!") {
        rest = rest.split_once('\n').map_or("", |(_, r)| r);
    }
    loop {
        rest = rest.trim_start();
        if let Some(after) = rest.strip_prefix("//") {
            let (line, after) = after.split_once('\n').unwrap_or((after, ""));
            if line.trim_start().starts_with(directive) {
                return true;
            }
            rest = after;
        } else if let Some(after) = rest.strip_prefix("/*") {
            let Some((comment, after)) = after.split_once("*/") else { return false };
            if comment.lines().any(|l| l.trim().trim_start_matches('*').trim_start().starts_with(directive)) {
                return true;
            }
            rest = after;
        } else {
            return false;
        }
    }
}

/// A class or an interface, by name and the scope that declares it.
struct Named<'b, 'a> {
    name: &'a str,
    scope: ScopeId,
    node: NodeId,
    class: Option<&'b Class<'a>>,
    interface: Option<&'b TSInterfaceDeclaration<'a>>,
}

/// The pack's one walk over the file.
pub fn walk(cx: &Cx, out: &mut Vec<Finding>) {
    let nodes = cx.semantic.nodes();
    let unchecked = checker_skips(cx.path(), cx.text());
    let mut declared = Vec::new();
    let mut unbound = BTreeSet::new();
    for node in cx.nodes() {
        match node.kind() {
            AstKind::Class(class) => {
                if let Some(id) = &class.id {
                    let scope = nodes.get_node(cx.parent(node.id()).0).scope_id();
                    declared.push(Named { name: id.name.as_str(), scope, node: node.id(), class: Some(class), interface: None });
                }
                unused_private_members(cx, class, out);
            }
            AstKind::TSInterfaceDeclaration(interface) => {
                let scope = nodes.get_node(cx.parent(node.id()).0).scope_id();
                let name = interface.id.name.as_str();
                declared.push(Named { name, scope, node: node.id(), class: None, interface: Some(interface) });
            }
            AstKind::TSNonNullExpression(assertion) if !cx.is_test() => non_null_chain(cx, node.id(), &assertion.expression, out),
            AstKind::LogicalExpression(logical) if logical.operator == LogicalOperator::Coalesce && !cx.is_test() => {
                if let Expression::TSNonNullExpression(left) = logical.left.without_parentheses() {
                    let message = "`!` asserts the left side is present, so the `??` default never applies".to_string();
                    out.push(cx.finding(&NON_NULL_ASSERTED_CHAIN_OR_COALESCE, left.node_id(), message));
                }
            }
            AstKind::TSEnumDeclaration(e) if e.r#const && cx.kind != FileKind::Test => {
                if let Some(symbol) = e.id.symbol_id.get()
                    && cx.is_exported(symbol)
                {
                    let message = format!(
                        "`{}` is an exported `const enum`: code compiled file by file finds no `{}` to import",
                        e.id.name, e.id.name
                    );
                    out.push(cx.finding(&CONST_ENUM_HAZARD, node.id(), message));
                }
            }
            AstKind::ThisExpression(_) if unchecked => unbound_this(cx, node.id(), &mut unbound, out),
            AstKind::CallExpression(call) => {
                process_exit(cx, node.id(), call, out);
                reduce_spread(cx, call, out);
            }
            AstKind::AssignmentExpression(assign) => loop_spread(cx, node.id(), assign, out),
            _ => {}
        }
    }
    declaration_merging(cx, &declared, out);
}

// ---- unsafe-declaration-merging ----

/// An interface merged into a class of the same scope that names a member the class does not
/// declare. An empty interface that only extends others is the mixin pattern: the mixins supply them.
fn declaration_merging(cx: &Cx, declared: &[Named], out: &mut Vec<Finding>) {
    for interface in declared.iter().filter(|d| d.interface.is_some()) {
        let Some(class) = declared.iter().filter(|d| d.name == interface.name && d.scope == interface.scope).find_map(|d| d.class) else {
            continue;
        };
        if class.declare {
            continue;
        }
        let decl = interface.interface.expect("filtered to interfaces");
        let members: BTreeSet<&str> = class_members(class).into_iter().collect();
        let missing: Vec<&str> = decl
            .body
            .body
            .iter()
            .filter_map(|s| match s {
                TSSignature::TSPropertySignature(p) => key_name(&p.key),
                TSSignature::TSMethodSignature(m) => key_name(&m.key),
                _ => None,
            })
            .filter(|name| !members.contains(name))
            .collect();
        let Some(first) = missing.first() else { continue };
        let message = format!(
            "interface `{}` merges into class `{}` and declares `{first}`, which the class never defines: instances lack it at runtime",
            interface.name, interface.name
        );
        out.push(cx.finding(&UNSAFE_DECLARATION_MERGING, interface.node, message));
    }
}

/// The names a class body declares, its constructor's parameter properties included.
fn class_members<'a>(class: &Class<'a>) -> Vec<&'a str> {
    let mut names = Vec::new();
    for element in &class.body.body {
        match element {
            ClassElement::MethodDefinition(m) => {
                names.extend(key_name(&m.key));
                if m.kind.is_constructor() {
                    names.extend(
                        m.value
                            .params
                            .items
                            .iter()
                            .filter(|p| p.has_modifier())
                            .filter_map(|p| p.pattern.get_binding_identifier().map(|b| b.name.as_str())),
                    );
                }
            }
            ClassElement::PropertyDefinition(p) => names.extend(key_name(&p.key)),
            ClassElement::AccessorProperty(p) => names.extend(key_name(&p.key)),
            _ => {}
        }
    }
    names
}

// ---- non-null-asserted-chain-or-coalesce ----

/// `a?.b!`: the `!` ends the chain, so it denies the `undefined` the `?.` produces; in `a?.b!.c`
/// it sits inside the chain and only claims `b`. And `(x ?? y)!` whose default may itself be absent.
fn non_null_chain(cx: &Cx, node: NodeId, inner: &Expression, out: &mut Vec<Finding>) {
    let inner = inner.without_parentheses();
    let message = if matches!(cx.parent(node).1, AstKind::ChainExpression(_)) || matches!(inner, Expression::ChainExpression(_)) {
        "`!` asserts the whole `?.` chain is present, though the `?.` yields `undefined` when it short-circuits"
    } else if let Expression::LogicalExpression(l) = inner
        && l.operator == LogicalOperator::Coalesce
        && may_be_absent(&l.right)
    {
        "`!` asserts the `??` result is present, though its default may itself be `undefined`"
    } else {
        return;
    };
    out.push(cx.finding(&NON_NULL_ASSERTED_CHAIN_OR_COALESCE, node, message.to_string()));
}

fn may_be_absent(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::ChainExpression(_) | Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined",
        _ => false,
    }
}

// ---- unused-private-class-member ----

/// `#x` or `private x` that no expression in the class names. Members only written are
/// `write-only-field`'s; members a decorator or a dynamic `this[key]` may reach are skipped.
fn unused_private_members(cx: &Cx, class: &Class, out: &mut Vec<Finding>) {
    let body = &class.body;
    let text = &cx.text()[body.span.start as usize..body.span.end as usize];
    let decorated = !class.decorators.is_empty();
    let dynamic = text.contains("this[");
    for element in &body.body {
        let (key, decorators, accessibility, span, is_constructor) = match element {
            ClassElement::MethodDefinition(m) => (&m.key, &m.decorators, m.accessibility, m.span, m.kind.is_constructor()),
            ClassElement::PropertyDefinition(p) if !p.declare => (&p.key, &p.decorators, p.accessibility, p.span, false),
            ClassElement::AccessorProperty(p) => (&p.key, &p.decorators, p.accessibility, p.span, false),
            _ => continue,
        };
        if is_constructor || !decorators.is_empty() {
            continue;
        }
        let (name, hash) = match key {
            PropertyKey::PrivateIdentifier(id) => (id.name.as_str(), true),
            key if accessibility == Some(TSAccessibility::Private) && !decorated && !dynamic => match key_name(key) {
                Some(name) => (name, false),
                None => continue,
            },
            _ => continue,
        };
        if !mentioned(text, body.span.start, span, name, hash) {
            let shown = if hash { format!("#{name}") } else { name.to_string() };
            let message = format!("`{shown}` is private and nothing in the class uses it");
            out.push(cx.text_finding(&UNUSED_PRIVATE_CLASS_MEMBER, key.span().start, key.span().end, &shown, message));
        }
    }
}

/// Whether the class body names the member anywhere outside its own declaration: `.x`, `#x`,
/// `'x'`, or `{ x }` in a destructuring.
fn mentioned(text: &str, offset: u32, declaration: Span, name: &str, hash: bool) -> bool {
    let (start, end) = ((declaration.start - offset) as usize, (declaration.end - offset) as usize);
    let outside = |at: usize| at < start || at >= end;
    let bytes = text.as_bytes();
    let word_end = |at: usize| bytes.get(at + name.len()).is_none_or(|b| !(b.is_ascii_alphanumeric() || *b == b'_' || *b == b'$'));
    text.match_indices(name).any(|(at, _)| {
        if !outside(at) || !word_end(at) || at == 0 {
            return false;
        }
        let before = bytes[at - 1];
        if hash {
            return before == b'#';
        }
        let quoted = matches!(before, b'\'' | b'"' | b'`') && bytes.get(at + name.len()) == Some(&before);
        let member = before == b'.';
        let shorthand = matches!(text[..at].trim_end().as_bytes().last(), Some(b'{' | b','));
        member || quoted || shorthand
    })
}

// ---- unbound-this-in-function ----

/// `this` in a function the file calls only plainly, `f()`, in strict code: it is `undefined`.
/// Methods, constructors, callbacks, functions passed or stored, and those with a JSDoc `@this`
/// have a receiver someone else picks.
fn unbound_this(cx: &Cx, this: NodeId, reported: &mut BTreeSet<NodeId>, out: &mut Vec<Finding>) {
    let mut function = None;
    for (id, kind) in cx.ancestors(this) {
        match kind {
            AstKind::Function(_) => {
                function = Some(id);
                break;
            }
            AstKind::Class(_) | AstKind::StaticBlock(_) | AstKind::PropertyDefinition(_) | AstKind::AccessorProperty(_) => return,
            _ => {}
        }
    }
    let Some(function) = function.filter(|f| !reported.contains(f)) else { return };
    let AstKind::Function(f) = cx.semantic.nodes().kind(function) else { return };
    if f.this_param.is_some() || !strict(cx, function) || documents_this(cx, f.span) {
        return;
    }
    let plainly_called = match cx.parent(function) {
        (_, AstKind::CallExpression(call)) => call.callee.get_inner_expression().span() == f.span,
        (_, AstKind::Program(_) | AstKind::FunctionBody(_) | AstKind::BlockStatement(_)) | (_, AstKind::VariableDeclarator(_)) => {
            let Some(symbol) = cx.function_symbol(function) else { return };
            only_called(cx, symbol)
        }
        _ => false,
    };
    if !plainly_called {
        return;
    }
    reported.insert(function);
    let message = "this function is only called plainly, so `this` in it is `undefined` in strict code".to_string();
    out.push(cx.finding(&UNBOUND_THIS_IN_FUNCTION, this, message));
}

/// A function the file calls by name only, never as a constructor or with a receiver, never
/// passing or exporting it. Capitalized names are constructors.
fn only_called(cx: &Cx, symbol: SymbolId) -> bool {
    let name = cx.semantic.scoping().symbol_name(symbol);
    if name.starts_with(|c: char| c.is_ascii_uppercase()) {
        return false;
    }
    cx.only_calls(symbol).is_some_and(|calls| !calls.is_empty())
}

/// Code under `"use strict"`, in a module, or in a class body.
fn strict(cx: &Cx, function: NodeId) -> bool {
    let program = cx.semantic.nodes().program();
    let module = program.body.iter().any(|s| {
        matches!(
            s,
            Statement::ImportDeclaration(_)
                | Statement::ExportDeclaration(_)
                | Statement::ExportNamedDeclaration(_)
                | Statement::ExportFromDeclaration(_)
                | Statement::ExportDefaultDeclaration(_)
                | Statement::ExportAllDeclaration(_)
        )
    });
    let use_strict = |directives: &[oxc_ast::ast::Directive]| directives.iter().any(|d| d.directive == "use strict");
    module
        || use_strict(&program.directives)
        || std::iter::once((function, cx.semantic.nodes().kind(function))).chain(cx.ancestors(function)).any(|(_, kind)| match kind {
            AstKind::FunctionBody(body) => use_strict(&body.directives),
            AstKind::Class(_) => true,
            _ => false,
        })
}

/// A JSDoc `@this` tag in a comment ending right before the function or its declaration.
fn documents_this(cx: &Cx, function: Span) -> bool {
    let text = cx.text();
    cx.comments().any(|(comment, body)| {
        let between = text.get(comment.span.end as usize..function.start as usize);
        body.contains("@this") && between.is_some_and(|b| b.len() < 200 && !b.contains(';') && !b.contains('}'))
    })
}

// ---- library-process-exit ----

/// Path segments of code that runs as its own program, not as the library.
const PROGRAM_DIRS: &[&str] = &["bin", "cli", "scripts", "script", "tools", "examples", "example", "demo", "benchmarks", "bench"];
/// Process events whose default action ends the process anyway.
const EXIT_EVENTS: &[&str] = &["SIGINT", "SIGTERM", "SIGHUP", "SIGBREAK", "SIGQUIT", "uncaughtException", "unhandledRejection"];
/// Words of a function's name that say it is a program's own entry.
const PROGRAM_WORDS: &[&str] = &["cli", "command", "main"];

/// `process.exit()` in a library's source, unless the code is the program itself or exiting is
/// what the program asked for: a command-line entry, a statement at module level, a `require.main
/// === module` block, a function named for a command or `main`, a handler of an event that ends the
/// process anyway, an exit under or after a condition on the function's own parameters
/// (`if (!exitOnError) throw error`), or
/// a module that forks or spawns the processes it then supervises.
fn process_exit(cx: &Cx, node: NodeId, call: &CallExpression, out: &mut Vec<Finding>) {
    let Expression::StaticMemberExpression(callee) = call.callee.get_inner_expression() else { return };
    let Expression::Identifier(process) = callee.object.get_inner_expression() else { return };
    if callee.property.name != "exit" || process.name != "process" || cx.kind != FileKind::Source {
        return;
    }
    let path = cx.path();
    let text = cx.text();
    if crate::workspace::cli_path(path)
        || path.as_str().split('/').any(|dir| PROGRAM_DIRS.contains(&dir))
        || text.starts_with("#!")
        || text.contains("child_process")
    {
        return;
    }
    let Some(function) = cx.enclosing_function(node) else { return };
    let named_for_program = std::iter::once(function)
        .chain(cx.ancestors(function).filter(|(_, k)| super::is_function(k)).map(|(id, _)| id))
        .any(|f| cx.function_name(f).is_some_and(|name| super::words(name).iter().any(|w| PROGRAM_WORDS.contains(&w.as_str()))));
    let handles_exit_event = cx.function_symbol(function).is_some_and(|symbol| {
        cx.semantic
            .scoping()
            .get_resolved_references(symbol)
            .any(|r| matches!(cx.parent(r.node_id()).1, AstKind::CallExpression(c) if exit_event_listener(c)))
    });
    let scoping = cx.semantic.scoping();
    let reads_parameter = |test: &Expression| {
        let span = test.span();
        cx.nodes().filter(|n| span.contains_inclusive(n.kind().span())).any(|n| match n.kind() {
            AstKind::IdentifierReference(id) => scoping.get_reference(id.reference_id()).symbol_id().is_some_and(|symbol| {
                super::is_parameter(cx, symbol) && cx.enclosing_function(scoping.symbol_declaration(symbol)) == Some(function)
            }),
            _ => false,
        })
    };
    let program_part = cx.ancestors(node).any(|(_, kind)| match kind {
        AstKind::IfStatement(i) => {
            let test = &text[i.test.span().start as usize..i.test.span().end as usize];
            test.contains("require.main") || test.contains("import.meta.main") || reads_parameter(&i.test)
        }
        AstKind::ConditionalExpression(c) => reads_parameter(&c.test),
        AstKind::LogicalExpression(l) => reads_parameter(&l.left),
        AstKind::CallExpression(c) => exit_event_listener(c),
        _ => false,
    });
    let guarded = cx.ancestors(node).take_while(|(id, _)| *id != function).any(|(id, _)| {
        cx.sibling_statements(id).is_some_and(|statements| {
            let start = cx.semantic.nodes().kind(id).span().start;
            statements.iter().take_while(|s| s.span().end <= start).any(|s| {
                matches!(s, Statement::IfStatement(i) if reads_parameter(&i.test) && !super::can_complete(std::slice::from_ref(&i.consequent)))
            })
        })
    });
    if !(named_for_program || handles_exit_event || program_part || guarded) {
        let message = "`process.exit()` in a library ends the program that imported it, pending writes included".to_string();
        out.push(cx.finding(&LIBRARY_PROCESS_EXIT, node, message));
    }
}

/// `process.on('SIGINT', …)`: a listener of an event whose default action ends the process.
fn exit_event_listener(call: &CallExpression) -> bool {
    matches!(super::callee_name(&call.callee), Some("on" | "once" | "addListener"))
        && matches!(call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression),
            Some(Expression::StringLiteral(s)) if s.value.as_str().is_some_and(|v| EXIT_EVENTS.contains(&v)))
}

// ---- accumulating-spread-in-loop ----

/// The spread of `symbol` in an object or array literal: `{ ...acc, … }`, `[...acc, …]`.
fn spreads(e: &Expression, symbol: SymbolId, cx: &Cx) -> bool {
    let is_symbol = |e: &Expression| match e.get_inner_expression() {
        Expression::Identifier(id) => cx.semantic.scoping().get_reference(id.reference_id()).symbol_id() == Some(symbol),
        _ => false,
    };
    match e.get_inner_expression() {
        Expression::ObjectExpression(o) => {
            o.properties.iter().any(|p| matches!(p, ObjectPropertyKind::SpreadProperty(s) if is_symbol(&s.argument)))
        }
        Expression::ArrayExpression(a) => {
            a.elements.iter().any(|e| matches!(e, ArrayExpressionElement::SpreadElement(s) if is_symbol(&s.argument)))
        }
        _ => false,
    }
}

const SPREAD_MESSAGE: &str = "this copies the whole accumulator on every step: quadratic in the number of items";

/// `acc = { ...acc, … }` in a loop of the same function, where every write to `acc` inside the
/// loop grows it so: a variable the loop also resets is a queue, not an accumulator.
fn loop_spread(cx: &Cx, node: NodeId, assign: &AssignmentExpression, out: &mut Vec<Finding>) {
    let AssignmentTarget::AssignmentTargetIdentifier(target) = &assign.left else { return };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = scoping.get_reference(target.reference_id()).symbol_id() else { return };
    if assign.operator != AssignmentOperator::Assign || !spreads(&assign.right, symbol, cx) {
        return;
    }
    let looping = cx.ancestors(node).take_while(|(_, kind)| !super::is_function(kind)).find(|(_, kind)| {
        matches!(
            kind,
            AstKind::ForStatement(_)
                | AstKind::ForInStatement(_)
                | AstKind::ForOfStatement(_)
                | AstKind::WhileStatement(_)
                | AstKind::DoWhileStatement(_)
        )
    });
    let Some((_, looping)) = looping else { return };
    let grows_only = scoping.get_resolved_references(symbol).filter(|r| r.is_write() && cx.within(r.node_id(), looping.span())).all(|r| {
        matches!(cx.parent(r.node_id()).1, AstKind::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign && spreads(&a.right, symbol, cx))
    });
    if grows_only {
        out.push(cx.finding(&ACCUMULATING_SPREAD_IN_LOOP, node, SPREAD_MESSAGE.to_string()));
    }
}

/// `xs.reduce((acc, x) => ({ ...acc, … }), init)`: the callback returns a copy of its accumulator.
fn reduce_spread(cx: &Cx, call: &CallExpression, out: &mut Vec<Finding>) {
    if !matches!(super::callee_name(&call.callee), Some("reduce" | "reduceRight"))
        || !matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(_))
    {
        return;
    }
    let (params, statements, expression) = match call.arguments.first() {
        Some(Argument::ArrowFunctionExpression(f)) => match &f.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(b) => (&f.params, Some(&b.statements), None),
            _ => (&f.params, None, f.body.as_expression()),
        },
        Some(Argument::FunctionExpression(f)) => (&f.params, f.body.as_ref().map(|b| &b.statements), None),
        _ => return,
    };
    let Some(symbol) = params.items.first().and_then(|p| p.pattern.get_binding_identifier()).and_then(|b| b.symbol_id.get()) else {
        return;
    };
    let mut returned: Vec<&Expression> = expression.into_iter().collect();
    if let Some(statements) = statements {
        collect_returns(statements, &mut returned);
    }
    for value in returned.into_iter().filter(|v| spreads(v, symbol, cx)) {
        out.push(cx.finding(&ACCUMULATING_SPREAD_IN_LOOP, value.get_inner_expression().node_id(), SPREAD_MESSAGE.to_string()));
    }
}

/// The arguments of `return`s among `statements`, nested blocks included, functions excluded.
fn collect_returns<'b, 'a>(statements: &'b [Statement<'a>], out: &mut Vec<&'b Expression<'a>>) {
    for statement in statements {
        match statement {
            Statement::ReturnStatement(r) => out.extend(r.argument.as_ref()),
            Statement::BlockStatement(b) => collect_returns(&b.body, out),
            Statement::IfStatement(i) => {
                collect_returns(std::slice::from_ref(&i.consequent), out);
                if let Some(alternate) = &i.alternate {
                    collect_returns(std::slice::from_ref(alternate), out);
                }
            }
            _ => {}
        }
    }
}
