//! Pack B, operators and built-ins: one walk over a file's nodes, a rule per arm.

use super::Cx;
use super::pack_bindings::{checker_covers, global};
use crate::finding::Finding;
use crate::front::fingerprint;
use crate::rules::pack_rule;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, AssignmentExpression, AssignmentOperator, AssignmentTarget, BinaryExpression, BinaryOperator, BindingPattern, CallExpression,
    ChainExpression, Expression, LogicalExpression, LogicalOperator, NewExpression, ObjectExpression, ObjectPropertyKind, SwitchStatement,
    UnaryOperator, VariableDeclarationKind,
};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::GetSpan;

pack_rule!(
    COERCING_GLOBAL_ISNAN_ISFINITE,
    "coercing-global-isnan-isfinite",
    Operators,
    P2,
    Correctness,
    Local,
    "`isNaN(value)` or `isFinite(value)` on a value that is not a number: it coerces first, so `isNaN('')` is `false`",
    "use `Number.isNaN` or `Number.isFinite`"
);

pack_rule!(
    UNSAFE_OPTIONAL_CHAINING,
    "unsafe-optional-chaining",
    Operators,
    P1,
    Correctness,
    Local,
    "`a?.b + 1`, `const { x } = a?.b` or `new a?.B()`: the chain yields `undefined` where a value is required",
    "give the chain a default (`a?.b ?? 0`), or check `a` first"
);

pack_rule!(
    NUMERIC_PRECISION_LOSS,
    "numeric-precision-loss",
    Operators,
    P1,
    Correctness,
    Local,
    "An integer literal above `2 ** 53` or a decimal literal with more digits than a double keeps: the value in the program differs from the one written",
    "use a `bigint` (`123n`), or a string for the exact value"
);

pack_rule!(
    BAD_BITWISE_OR_XOR_POWER,
    "bad-bitwise-or-xor-power",
    Operators,
    P1,
    Correctness,
    Local,
    "`2 ^ 8` meant as a power, `a | b` on booleans, a shift count outside 0 to 31, or a mask that can never match",
    "use `**` for powers, `||` for booleans, and a shift count the operator keeps"
);

pack_rule!(
    BROKEN_COMPARISON_CHAIN_OR_RANGE,
    "broken-comparison-chain-or-range",
    Operators,
    P1,
    Correctness,
    Local,
    "`a < b < c`, or a range test that can never hold (`x > 5 && x < 3`)",
    "compare each pair: `a < b && b < c`, and fix the bounds"
);

pack_rule!(
    MISREFACTORED_ASSIGN_OP,
    "misrefactored-assign-op",
    Operators,
    P1,
    Correctness,
    Local,
    "`a += a + b` or `a -= a - b`: the target repeated inside a compound assignment",
    "write `a += b`, or `a = a + b`"
);

pack_rule!(
    STRING_CASE_OR_CHAR_MISMATCH,
    "string-case-or-char-mismatch",
    Operators,
    P1,
    Correctness,
    Local,
    "`s.toLowerCase() === 'Foo'` or `s.charAt(0) === 'ab'`: a comparison that can never be true",
    "compare with a value of the same case and length"
);

pack_rule!(
    BOXED_PRIMITIVE_WRAPPER,
    "boxed-primitive-wrapper",
    Operators,
    P2,
    Correctness,
    Local,
    "`new String(s)`, `new Number(n)` or `new Boolean(b)`: an object that is always truthy and never `===` the primitive",
    "call the function without `new`, or use the primitive"
);

pack_rule!(
    UNUSED_EXPRESSION_STATEMENT,
    "unused-expression-statement",
    Operators,
    P2,
    Correctness,
    Local,
    "An expression statement whose value is thrown away and that changes nothing: `a === b;`, `x.y;`, `f;`",
    "assign or return the value, or remove the statement"
);

pack_rule!(
    INVALID_NAN_OR_NEG_ZERO_CHECK,
    "invalid-nan-or-neg-zero-check",
    Operators,
    P1,
    Correctness,
    Local,
    "`x === NaN`, `case NaN`, `xs.indexOf(NaN)` or `x === -0`: comparisons that never tell `NaN` or `-0` apart",
    "use `Number.isNaN(x)`, `xs.includes(NaN)` or `Object.is(x, -0)`"
);

pack_rule!(
    ARRAY_FILL_SHARED_REFERENCE,
    "array-fill-shared-reference",
    Operators,
    P1,
    Correctness,
    Local,
    "`new Array(n).fill([])` or `.fill({})`: every element is the same object",
    "create each element: `Array.from({ length: n }, () => [])`"
);

pack_rule!(
    COLLECTION_MISUSE,
    "collection-misuse",
    Operators,
    P1,
    Correctness,
    Local,
    "`map[key]` or `map.key` on a `Map`, `set.has(obj)` with a freshly created object, or `Object.keys(map)`: a lookup that never finds what was stored",
    "use `map.get(key)` and `map.has(key)`, and look up the same object that was stored"
);

pack_rule!(
    INVALID_FETCH_OPTIONS,
    "invalid-fetch-options",
    Operators,
    P1,
    Correctness,
    Local,
    "`fetch(url, { method: 'GET', body })`, a `body` that is an object, or `headers` that are not strings: the request throws or sends `[object Object]`",
    "send `JSON.stringify(body)` with a method that takes a body"
);

pack_rule!(
    ARRAY_CALLBACK_EXTRA_ARGS,
    "array-callback-extra-args",
    Operators,
    P1,
    Correctness,
    Local,
    "`xs.map(parseInt)` or `xs.forEach(fn)` where `fn` takes a second parameter that means something else: the index is passed as it",
    "wrap the function: `xs.map((x) => parseInt(x, 10))`"
);

pack_rule!(
    BROKEN_DATE_OR_BUFFER_API,
    "broken-date-or-buffer-api",
    Operators,
    P1,
    Correctness,
    Local,
    "`new Date(2024, 12, 1)` (months count from 0), `new Date(2024)` (milliseconds, not a year) or `new Buffer(n)`",
    "pass the month from 0 to 11, a full date, and use `Buffer.from` or `Buffer.alloc`"
);

/// The pack's one walk over the file.
pub fn walk(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.semantic.source_type().is_typescript_definition() {
        return;
    }
    let checked = checker_covers(cx);
    for node in cx.nodes() {
        let id = node.id();
        match node.kind() {
            AstKind::CallExpression(c) => call(cx, id, c, checked, out),
            AstKind::NewExpression(n) => new(cx, id, n, out),
            AstKind::ChainExpression(c) => optional_chain(cx, id, c, checked, out),
            AstKind::NumericLiteral(n) => precision(cx, id, n.value, n.span.source_text(cx.text()), out),
            AstKind::BinaryExpression(b) => binary(cx, id, b, checked, out),
            AstKind::LogicalExpression(l) if l.operator == LogicalOperator::And => empty_range(cx, id, l, out),
            AstKind::AssignmentExpression(a) => misrefactored(cx, id, a, out),
            AstKind::SwitchStatement(s) => switch(cx, s, out),
            AstKind::ExpressionStatement(s) if !matches!(cx.parent(id).1, AstKind::LabeledStatement(_)) => {
                unused_expression(cx, id, &s.expression, out)
            }
            AstKind::ComputedMemberExpression(m) if !checked => {
                let symbol_key = matches!(m.expression.get_inner_expression(), Expression::StaticMemberExpression(k) if global(cx, &k.object) == Some("Symbol"));
                if let Some(kind) = collection(cx, &m.object).filter(|_| !symbol_key) {
                    let name = m.object.span().source_text(cx.text());
                    let message = format!(
                        "`{name}[…]` is a property of the `{kind}` object, not one of its entries; use {}",
                        entry_methods(name, kind)
                    );
                    out.push(cx.finding(&COLLECTION_MISUSE, id, message));
                }
            }
            AstKind::StaticMemberExpression(m) if !checked => {
                if let Some(kind) = collection(cx, &m.object)
                    && !COLLECTION_MEMBERS.contains(&m.property.name.as_str())
                {
                    let name = m.object.span().source_text(cx.text());
                    let message = format!("`{name}.{}` is not a member of `{kind}`; use {}", m.property.name, entry_methods(name, kind));
                    out.push(cx.finding(&COLLECTION_MISUSE, id, message));
                }
            }
            _ => {}
        }
    }
}

/// How a collection's entries are read and written.
fn entry_methods(name: &str, kind: &str) -> String {
    match kind {
        "Map" | "WeakMap" => format!("`{name}.get` and `{name}.set`"),
        _ => format!("`{name}.has` and `{name}.add`"),
    }
}

/// What the syntax alone says an expression evaluates to.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Tag {
    Number,
    String,
    Boolean,
    Object,
    Unknown,
}

fn tag(cx: &Cx, e: &Expression, depth: u8) -> Tag {
    match e.get_inner_expression() {
        Expression::NumericLiteral(_) => Tag::Number,
        Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => Tag::String,
        Expression::BooleanLiteral(_) => Tag::Boolean,
        Expression::ObjectExpression(_)
        | Expression::ArrayExpression(_)
        | Expression::ArrowFunctionExpression(_)
        | Expression::FunctionExpression(_) => Tag::Object,
        Expression::BinaryExpression(b) if b.operator.is_equality() || b.operator.is_compare() || b.operator.is_relational() => {
            Tag::Boolean
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            match (tag(cx, &b.left, depth), tag(cx, &b.right, depth)) {
                (Tag::String, _) | (_, Tag::String) => Tag::String,
                (Tag::Number, Tag::Number) => Tag::Number,
                _ => Tag::Unknown,
            }
        }
        Expression::BinaryExpression(_) => Tag::Number,
        Expression::UnaryExpression(u) => match u.operator {
            UnaryOperator::LogicalNot | UnaryOperator::Delete => Tag::Boolean,
            UnaryOperator::Typeof => Tag::String,
            UnaryOperator::Void => Tag::Unknown,
            _ => Tag::Number,
        },
        Expression::Identifier(_) if depth < 4 => const_init(cx, e).map_or(Tag::Unknown, |init| tag(cx, init, depth + 1)),
        _ => Tag::Unknown,
    }
}

/// Whether two expressions are the same text and shape, and evaluating them has no effect.
fn same(cx: &Cx, a: &Expression, b: &Expression) -> bool {
    let (a, b) = (a.get_inner_expression(), b.get_inner_expression());
    a.span().source_text(cx.text()) == b.span().source_text(cx.text())
        && fingerprint::content(cx.semantic, a.node_id()) == fingerprint::content(cx.semantic, b.node_id())
        && super::is_pure(cx, a)
}

/// The symbol an identifier reads.
fn symbol(cx: &Cx, e: &Expression) -> Option<SymbolId> {
    let Expression::Identifier(id) = e.get_inner_expression() else { return None };
    cx.semantic.scoping().get_reference(id.reference_id.get()?).symbol_id()
}

/// The initializer of the `const` an identifier reads.
fn const_init<'a>(cx: &Cx<'_, 'a>, e: &Expression) -> Option<&'a Expression<'a>> {
    let declaration = cx.semantic.scoping().symbol_declaration(symbol(cx, e)?);
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(declaration) else { return None };
    let AstKind::VariableDeclaration(list) = cx.parent(declaration).1 else { return None };
    (list.kind == VariableDeclarationKind::Const).then_some(d.init.as_ref()?)
}

/// `NaN` or `Number.NaN`.
fn is_nan(cx: &Cx, e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::StaticMemberExpression(m) => m.property.name == "NaN" && global(cx, &m.object) == Some("Number"),
        e => global(cx, e) == Some("NaN"),
    }
}

/// An object, array or function created where it is written, which nothing else can hold.
fn is_fresh(cx: &Cx, e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::ObjectExpression(_)
        | Expression::ArrayExpression(_)
        | Expression::ArrowFunctionExpression(_)
        | Expression::FunctionExpression(_) => true,
        Expression::NewExpression(n) => {
            global(cx, &n.callee).is_none_or(|name| matches!(name, "Map" | "Set" | "Array" | "Object" | "WeakMap" | "WeakSet"))
        }
        _ => false,
    }
}

const COLLECTION_MEMBERS: &[&str] = &[
    "get",
    "set",
    "has",
    "add",
    "delete",
    "clear",
    "size",
    "forEach",
    "keys",
    "values",
    "entries",
    "constructor",
    "union",
    "intersection",
    "difference",
    "symmetricDifference",
    "isSubsetOf",
    "isSupersetOf",
    "isDisjointFrom",
    "getOrInsert",
    "getOrInsertComputed",
    "toString",
];

/// `Map` or `Set` when an expression reads a variable that only ever holds `new Map(…)` or `new Set(…)`.
fn collection(cx: &Cx, e: &Expression) -> Option<&'static str> {
    let symbol = symbol(cx, e)?;
    let scoping = cx.semantic.scoping();
    let declaration = scoping.symbol_declaration(symbol);
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(declaration) else { return None };
    let Some(Expression::NewExpression(n)) = d.init.as_ref().map(Expression::get_inner_expression) else { return None };
    let kind = match global(cx, &n.callee)? {
        "Map" => "Map",
        "Set" => "Set",
        "WeakMap" => "WeakMap",
        "WeakSet" => "WeakSet",
        _ => return None,
    };
    scoping.get_resolved_references(symbol).all(|r| !r.is_write()).then_some(kind)
}

fn first_argument<'b, 'a>(arguments: &'b [Argument<'a>]) -> Option<&'b Expression<'a>> {
    arguments.first().and_then(Argument::as_expression)
}

/// Array methods that call their callback with the element, its index and the array.
const ITERATING: &[&str] = &["map", "forEach", "filter", "some", "every", "find", "findIndex", "findLast", "findLastIndex", "flatMap"];

fn call(cx: &Cx, id: NodeId, c: &CallExpression, checked: bool, out: &mut Vec<Finding>) {
    if let Some(name @ ("isNaN" | "isFinite")) = global(cx, &c.callee)
        && let Some(argument) = first_argument(&c.arguments)
        && matches!(tag(cx, argument, 0), Tag::String | Tag::Boolean | Tag::Object)
    {
        let message = format!(
            "`{name}` converts its argument to a number first, so a value that is not a number gives a wrong answer; use `Number.{name}`"
        );
        out.push(cx.finding(&COERCING_GLOBAL_ISNAN_ISFINITE, id, message));
    }
    if is_fetch(cx, &c.callee)
        && let Some(Expression::ObjectExpression(options)) =
            c.arguments.get(1).and_then(Argument::as_expression).map(Expression::get_inner_expression)
    {
        fetch_options(cx, id, options, checked, out);
    }
    if global(cx, &c.callee) == Some("Buffer") {
        out.push(cx.finding(&BROKEN_DATE_OR_BUFFER_API, id, BUFFER.into()));
    }
    let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { return };
    let method = m.property.name.as_str();
    let argument = first_argument(&c.arguments);
    match method {
        "fill" if argument.is_some_and(|a| is_fresh(cx, a)) && element_mutated(cx, id) => {
            let message =
                "every element is the same object, so changing one changes all; create each with `Array.from({ length: n }, () => …)`"
                    .to_string();
            out.push(cx.finding(&ARRAY_FILL_SHARED_REFERENCE, id, message));
        }
        "indexOf" | "lastIndexOf" if argument.is_some_and(|a| is_nan(cx, a)) => {
            out.push(cx.finding(&INVALID_NAN_OR_NEG_ZERO_CHECK, id, format!("`{method}(NaN)` is always `-1`; use `includes(NaN)`")));
        }
        "includes" | "indexOf" | "lastIndexOf" if argument.is_some_and(|a| is_fresh(cx, a)) => {
            let message = format!("`{method}` compares by identity, and an object created in the call is in no array");
            out.push(cx.finding(&COLLECTION_MISUSE, id, message));
        }
        "has" | "get" | "delete" if argument.is_some_and(|a| is_fresh(cx, a)) && collection(cx, &m.object).is_some() => {
            let message =
                format!("`{method}` looks up an object created in the call, which no `Map` or `Set` holds; look up the stored key");
            out.push(cx.finding(&COLLECTION_MISUSE, id, message));
        }
        "keys" | "values" | "entries"
            if argument.is_some_and(|a| collection(cx, a).is_some()) && global(cx, &m.object) == Some("Object") =>
        {
            let message =
                format!("`Object.{method}` of a `Map` or `Set` is `[]`: its entries are not properties; call its own `.{method}()`");
            out.push(cx.finding(&COLLECTION_MISUSE, id, message));
        }
        "stringify" if argument.is_some_and(|a| collection(cx, a).is_some()) && global(cx, &m.object) == Some("JSON") => {
            let message = "`JSON.stringify` of a `Map` or `Set` is `{}`; convert it first, as with `Object.fromEntries(map)`".to_string();
            out.push(cx.finding(&COLLECTION_MISUSE, id, message));
        }
        "UTC" if global(cx, &m.object) == Some("Date") => month(cx, id, &c.arguments, out),
        _ if ITERATING.contains(&method) => {
            if let Some(argument) = argument {
                extra_args(cx, id, method, argument, out);
            }
        }
        _ => {}
    }
}

/// Methods that change the object they are called on.
const MUTATING: &[&str] =
    &["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin", "set", "add", "delete", "clear"];

/// Whether the array a `.fill(…)` call makes is kept in a variable and one of its elements is
/// changed through it: `grid[i].push(x)`, `grid[i][j] = x` or `grid[i].k = x`.
fn element_mutated(cx: &Cx, fill: NodeId) -> bool {
    let AstKind::VariableDeclarator(d) = cx.parent(fill).1 else { return false };
    let Some(symbol) = d.id.get_binding_identifier().and_then(|b| b.symbol_id.get()) else { return false };
    cx.semantic.scoping().get_resolved_references(symbol).any(|r| {
        let (element, AstKind::ComputedMemberExpression(_)) = cx.parent(r.node_id()) else { return false };
        match cx.parent(element) {
            (member, AstKind::StaticMemberExpression(m)) => {
                MUTATING.contains(&m.property.name.as_str()) && matches!(cx.parent(member).1, AstKind::CallExpression(_))
                    || matches!(cx.parent(member).1, AstKind::AssignmentExpression(a) if a.left.span() == m.span)
            }
            (_, AstKind::ComputedMemberExpression(m)) => {
                matches!(cx.parent(cx.parent(element).0).1, AstKind::AssignmentExpression(a) if a.left.span() == m.span)
            }
            _ => false,
        }
    })
}

fn is_fetch(cx: &Cx, callee: &Expression) -> bool {
    match callee.get_inner_expression() {
        Expression::StaticMemberExpression(m) => {
            m.property.name == "fetch" && matches!(global(cx, &m.object), Some("window" | "globalThis" | "self"))
        }
        callee => global(cx, callee) == Some("fetch"),
    }
}

fn fetch_options(cx: &Cx, id: NodeId, options: &ObjectExpression, checked: bool, out: &mut Vec<Finding>) {
    let mut method = None;
    let mut body = None;
    let mut headers = None;
    for property in &options.properties {
        let ObjectPropertyKind::ObjectProperty(p) = property else { return };
        match super::key_name(&p.key) {
            Some("method") => method = Some(&p.value),
            Some("body") => body = Some(&p.value),
            Some("headers") => headers = Some(&p.value),
            _ => {}
        }
    }
    let read = match method.map(Expression::get_inner_expression) {
        None => Some("GET".to_string()),
        Some(Expression::StringLiteral(s)) => s.value.as_str().map(str::to_uppercase).filter(|m| m == "GET" || m == "HEAD"),
        Some(_) => None,
    };
    if let Some(body) = body {
        let absent = matches!(body.get_inner_expression(), Expression::NullLiteral(_)) || global(cx, body) == Some("undefined");
        if let Some(read) = read.filter(|_| !absent) {
            let message = format!(
                "`fetch` throws a `TypeError` for a `{read}` request with a `body`; send it with `POST` or another method that takes one"
            );
            out.push(cx.finding(&INVALID_FETCH_OPTIONS, id, message));
        }
        if !checked && tag(cx, body, 0) == Tag::Object {
            let message = "an object `body` is sent as the text `[object Object]`; send `JSON.stringify(body)`".to_string();
            out.push(cx.finding(&INVALID_FETCH_OPTIONS, id, message));
        }
    }
    if !checked
        && let Some(Expression::ObjectExpression(headers)) = headers.map(Expression::get_inner_expression)
        && headers.properties.iter().any(|h| matches!(h, ObjectPropertyKind::ObjectProperty(p) if tag(cx, &p.value, 0) == Tag::Object))
    {
        out.push(cx.finding(&INVALID_FETCH_OPTIONS, id, "a header whose value is an object is sent as `[object Object]`".into()));
    }
}

/// `xs.map(parseInt)`, or a callback whose second parameter has a default the index replaces.
fn extra_args(cx: &Cx, id: NodeId, method: &str, callback: &Expression, out: &mut Vec<Finding>) {
    let callback = callback.get_inner_expression();
    let parse_int = match callback {
        Expression::StaticMemberExpression(m) => m.property.name == "parseInt" && global(cx, &m.object) == Some("Number"),
        e => global(cx, e) == Some("parseInt"),
    };
    if parse_int {
        let message = format!(
            "`.{method}` passes each index as `parseInt`'s radix, so `['1', '2'].map(parseInt)` is `[1, NaN]`; pass `(s) => parseInt(s, 10)`"
        );
        out.push(cx.finding(&ARRAY_CALLBACK_EXTRA_ARGS, id, message));
        return;
    }
    let Some(symbol) = symbol(cx, callback) else { return };
    let declaration = cx.semantic.scoping().symbol_declaration(symbol);
    let params = match cx.semantic.nodes().kind(declaration) {
        AstKind::Function(f) => &f.params,
        AstKind::VariableDeclarator(d) => match d.init.as_ref().map(Expression::get_inner_expression) {
            Some(Expression::ArrowFunctionExpression(f)) => &f.params,
            Some(Expression::FunctionExpression(f)) => &f.params,
            _ => return,
        },
        _ => return,
    };
    let Some(second) = params.items.get(1) else { return };
    if second.initializer.is_none() && !second.optional {
        return;
    }
    let name = callback.span().source_text(cx.text());
    let parameter = match &second.pattern {
        BindingPattern::BindingIdentifier(b) => format!("`{}`", b.name),
        _ => "its second parameter".to_string(),
    };
    let message = format!("`.{method}({name})` passes each index as {parameter}, replacing that parameter's default");
    out.push(cx.finding(&ARRAY_CALLBACK_EXTRA_ARGS, id, message));
}

const BUFFER: &str = "`Buffer(…)` is deprecated and `Buffer(n)` can hold old memory; use `Buffer.from` or `Buffer.alloc`";

fn new(cx: &Cx, id: NodeId, n: &NewExpression, out: &mut Vec<Finding>) {
    match global(cx, &n.callee) {
        Some(name @ ("String" | "Number" | "Boolean")) => {
            let message = format!(
                "`new {name}(…)` makes an object that is always truthy and never `===` a primitive; call `{name}(…)` without `new`"
            );
            out.push(cx.finding(&BOXED_PRIMITIVE_WRAPPER, id, message));
        }
        Some("Buffer") => out.push(cx.finding(&BROKEN_DATE_OR_BUFFER_API, id, BUFFER.into())),
        Some("Date") => {
            if let [only] = n.arguments.as_slice()
                && let Some(Expression::NumericLiteral(year)) = only.as_expression().map(Expression::get_inner_expression)
                && let raw = year.span.source_text(cx.text())
                && raw.len() == 4
                && raw.bytes().all(|b| b.is_ascii_digit())
                && (1000.0..10000.0).contains(&year.value)
            {
                let message = format!(
                    "`new Date({raw})` is {raw} milliseconds after 1970, not the year {raw}; pass a date string or `new Date({raw}, 0)`"
                );
                out.push(cx.finding(&BROKEN_DATE_OR_BUFFER_API, id, message));
            }
            month(cx, id, &n.arguments, out);
        }
        _ => {}
    }
}

/// A month argument of 12 or more: months count from 0, so it rolls into a later year.
fn month(cx: &Cx, id: NodeId, arguments: &[Argument], out: &mut Vec<Finding>) {
    if let Some(Expression::NumericLiteral(m)) = arguments.get(1).and_then(Argument::as_expression).map(Expression::get_inner_expression)
        && arguments.len() >= 2
        && m.value >= 12.0
        && m.value.fract() == 0.0
    {
        let message = format!("months count from 0, so month `{}` rolls over into a later year", m.value);
        out.push(cx.finding(&BROKEN_DATE_OR_BUFFER_API, id, message));
    }
}

/// `a?.b` where `undefined` cannot go: destructured, spread, iterated or used in arithmetic.
fn optional_chain(cx: &Cx, id: NodeId, c: &ChainExpression, checked: bool, out: &mut Vec<Finding>) {
    let span = c.span;
    let is = |e: &Expression| e.get_inner_expression().span() == span;
    let text = span.source_text(cx.text());
    let (parent, kind) = cx.parent(id);
    let problem = match kind {
        AstKind::VariableDeclarator(d) if d.init.as_ref().is_some_and(is) && !matches!(d.id, BindingPattern::BindingIdentifier(_)) => {
            Some("destructuring it throws a `TypeError`")
        }
        AstKind::AssignmentExpression(a)
            if is(&a.right)
                && matches!(a.left, AssignmentTarget::ObjectAssignmentTarget(_) | AssignmentTarget::ArrayAssignmentTarget(_)) =>
        {
            Some("destructuring it throws a `TypeError`")
        }
        AstKind::SpreadElement(_) if !matches!(cx.parent(parent).1, AstKind::ObjectExpression(_)) => {
            Some("spreading it throws a `TypeError`")
        }
        AstKind::ForOfStatement(f) if is(&f.right) => Some("iterating it throws a `TypeError`"),
        // `a?.length | 0` turns `undefined` into 0 on purpose; arithmetic gives `NaN`.
        AstKind::BinaryExpression(b) if b.operator.is_arithmetic() && b.operator != BinaryOperator::Addition => {
            Some("arithmetic on it gives `NaN`")
        }
        _ if checked => None,
        AstKind::CallExpression(call) if is(&call.callee) => Some("calling it throws a `TypeError`"),
        AstKind::NewExpression(n) if is(&n.callee) => Some("`new` on it throws a `TypeError`"),
        AstKind::StaticMemberExpression(m) if is(&m.object) => Some("reading a property of it throws a `TypeError`"),
        AstKind::ComputedMemberExpression(m) if is(&m.object) => Some("reading a property of it throws a `TypeError`"),
        AstKind::BinaryExpression(b) if b.operator.is_relational() && is(&b.right) => {
            Some("`in` or `instanceof` on it throws a `TypeError`")
        }
        _ => None,
    };
    if let Some(problem) = problem {
        let message = format!("`{text}` is `undefined` when the chain stops early, and {problem}");
        out.push(cx.finding(&UNSAFE_OPTIONAL_CHAINING, id, message));
    }
}

/// A number literal whose written value is not the double the program holds.
fn precision(cx: &Cx, id: NodeId, value: f64, raw: &str, out: &mut Vec<Finding>) {
    let raw = raw.replace('_', "");
    let lost = if let Some((radix, digits)) = radix_digits(&raw) {
        u128::from_str_radix(digits, radix).is_ok_and(|exact| exact > 1 << 53 && value as u128 != exact)
    } else if raw.len() > 1 && raw.starts_with('0') && raw.bytes().all(|b| b.is_ascii_digit()) {
        false
    } else {
        !value.is_finite() || significant(&raw) != significant(&format!("{value:e}"))
    };
    if lost {
        let shown = if value.is_finite() { format!("{value}") } else { "Infinity".into() };
        let message = format!("`{raw}` cannot be held exactly by a number; the program reads it as `{shown}`");
        out.push(cx.finding(&NUMERIC_PRECISION_LOSS, id, message));
    }
}

fn radix_digits(raw: &str) -> Option<(u32, &str)> {
    let (prefix, digits) = raw.split_at_checked(2)?;
    let radix = match prefix {
        "0x" | "0X" => 16,
        "0o" | "0O" => 8,
        "0b" | "0B" => 2,
        _ => return None,
    };
    Some((radix, digits))
}

/// A decimal number's significant digits and the power of ten before them: `120.50` → `("1205", 3)`.
fn significant(text: &str) -> (String, i64) {
    let (mantissa, exponent) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
    let (int, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let all: String = int.chars().chain(frac.chars()).collect();
    let leading = all.len() - all.trim_start_matches('0').len();
    let digits = all.trim_start_matches('0').trim_end_matches('0').to_string();
    if digits.is_empty() {
        return (digits, 0);
    }
    let exponent: i64 = exponent.parse().unwrap_or(0);
    (digits, int.len() as i64 - leading as i64 + exponent)
}

/// An integer number literal's value, `-n` included.
fn integer(e: &Expression) -> Option<i64> {
    match e.get_inner_expression() {
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 && n.value.abs() < 9e15 => Some(n.value as i64),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => integer(&u.argument).map(|n| -n),
        _ => None,
    }
}

fn binary(cx: &Cx, id: NodeId, b: &BinaryExpression, checked: bool, out: &mut Vec<Finding>) {
    let (left, right) = (b.left.get_inner_expression(), b.right.get_inner_expression());
    let operator = b.operator;
    let mut report = |rule, message: String| out.push(cx.finding(rule, id, message));
    match operator {
        BinaryOperator::BitwiseXOR => {
            if let Expression::NumericLiteral(base) = left
                && matches!(base.span.source_text(cx.text()), "2" | "10")
                && matches!(right, Expression::NumericLiteral(_) | Expression::Identifier(_))
            {
                let exponent = right.span().source_text(cx.text());
                report(
                    &BAD_BITWISE_OR_XOR_POWER,
                    format!("`{} ^ {exponent}` is a bitwise XOR, not a power; write `{} ** {exponent}`", base.value, base.value),
                );
            }
        }
        BinaryOperator::BitwiseOR | BinaryOperator::BitwiseAnd
            if !checked && tag(cx, left, 0) == Tag::Boolean && tag(cx, right, 0) == Tag::Boolean =>
        {
            let logical = if operator == BinaryOperator::BitwiseOR { "||" } else { "&&" };
            let message =
                format!("`{}` on two booleans gives a number and always evaluates both sides; `{logical}` was meant", operator.as_str());
            report(&BAD_BITWISE_OR_XOR_POWER, message);
        }
        _ if operator.is_bitshift() => {
            if let Some(count) = integer(right).filter(|n| !(0..32).contains(n)) {
                let message = format!(
                    "a shift uses only the low 5 bits of its count, so `{} {count}` shifts by {}",
                    operator.as_str(),
                    count.rem_euclid(32)
                );
                report(&BAD_BITWISE_OR_XOR_POWER, message);
            }
        }
        _ if operator.is_equality() => {
            for (masked, constant) in [(left, right), (right, left)] {
                if let Some(message) = impossible_mask(cx, masked, constant) {
                    report(&BAD_BITWISE_OR_XOR_POWER, message);
                }
            }
            if !checked && (is_nan(cx, left) || is_nan(cx, right)) {
                report(&INVALID_NAN_OR_NEG_ZERO_CHECK, "nothing equals `NaN`, not even `NaN`; use `Number.isNaN(x)`".into());
            }
            if [left, right].iter().any(|e| matches!(e, Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation && matches!(u.argument.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0))) {
                report(&INVALID_NAN_OR_NEG_ZERO_CHECK, "`-0` equals `0` under `===`, so this does not tell them apart; use `Object.is(x, -0)`".into());
            }
            case_mismatch(cx, left, right)
                .or_else(|| case_mismatch(cx, right, left))
                .into_iter()
                .for_each(|m| report(&STRING_CASE_OR_CHAR_MISMATCH, m));
        }
        _ if operator.is_compare() => {
            if is_nan(cx, left) || is_nan(cx, right) {
                report(&INVALID_NAN_OR_NEG_ZERO_CHECK, "every comparison with `NaN` is `false`; use `Number.isNaN(x)`".into());
            }
            if !checked
                && matches!(left, Expression::BinaryExpression(inner) if inner.operator.is_compare())
                && matches!(b.left, Expression::BinaryExpression(_))
            {
                let message = format!(
                    "`{}` compares the boolean result of the first comparison with the last operand",
                    b.span.source_text(cx.text())
                );
                report(&BROKEN_COMPARISON_CHAIN_OR_RANGE, message);
            }
        }
        _ => {}
    }
}

/// `(x & 4) === 8` or `(x | 4) === 3`: a mask that rules out the constant it is compared with.
fn impossible_mask(cx: &Cx, masked: &Expression, constant: &Expression) -> Option<String> {
    let Expression::BinaryExpression(m) = masked else { return None };
    let (Some(mask), Some(value)) = ([&m.left, &m.right].into_iter().find_map(|e| integer(e)), integer(constant)) else { return None };
    if mask < 0 || value < 0 {
        return None;
    }
    let never = match m.operator {
        BinaryOperator::BitwiseAnd => value & !mask != 0,
        BinaryOperator::BitwiseOR => mask & !value != 0,
        _ => false,
    };
    never.then(|| format!("`{}` can never equal `{value}`: the mask rules out its bits", m.span.source_text(cx.text())))
}

/// `s.toLowerCase() === 'Foo'` or `s.charAt(0) === 'ab'`.
fn case_mismatch(cx: &Cx, call: &Expression, literal: &Expression) -> Option<String> {
    let (Expression::CallExpression(c), Expression::StringLiteral(s)) = (call, literal) else { return None };
    let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { return None };
    let value = s.value.as_str()?;
    let wrong = match m.property.name.as_str() {
        "toLowerCase" if c.arguments.is_empty() => value.chars().any(|ch| !ch.to_lowercase().eq(std::iter::once(ch))),
        "toUpperCase" if c.arguments.is_empty() => value.chars().any(|ch| !ch.to_uppercase().eq(std::iter::once(ch))),
        "charAt" => value.encode_utf16().count() > 1,
        _ => false,
    };
    wrong.then(|| format!("`{}` can never be `{}`", call.span().source_text(cx.text()), literal.span().source_text(cx.text())))
}

fn switch(cx: &Cx, s: &SwitchStatement, out: &mut Vec<Finding>) {
    let discriminant = s.discriminant.get_inner_expression();
    for case in &s.cases {
        let Some(test) = &case.test else { continue };
        let test = test.get_inner_expression();
        if is_nan(cx, test) {
            let message = "`case NaN` never matches: `switch` compares with `===`".to_string();
            out.push(cx.text_finding(&INVALID_NAN_OR_NEG_ZERO_CHECK, case.span.start, case.span.end, "case NaN", message));
        } else if let Some(message) = case_mismatch(cx, discriminant, test) {
            let subject = test.span().source_text(cx.text());
            out.push(cx.text_finding(&STRING_CASE_OR_CHAR_MISMATCH, case.span.start, case.span.end, subject, message));
        }
    }
}

/// `x > 5 && x < 3`: two bounds on one value that no number meets.
fn empty_range(cx: &Cx, id: NodeId, l: &LogicalExpression, out: &mut Vec<Finding>) {
    let (Some((a, low)), Some((b, high))) = (bound(&l.left), bound(&l.right)) else { return };
    let ((a, low), (b, high)) = if low.is_lower { ((a, low), (b, high)) } else { ((b, high), (a, low)) };
    if !low.is_lower || high.is_lower || !same(cx, a, b) {
        return;
    }
    let empty = low.value > high.value || (low.value == high.value && (low.strict || high.strict));
    if empty {
        let message = format!("`{}` can never be true: no number meets both bounds", l.span.source_text(cx.text()));
        out.push(cx.finding(&BROKEN_COMPARISON_CHAIN_OR_RANGE, id, message));
    }
}

struct Bound {
    is_lower: bool,
    strict: bool,
    value: f64,
}

/// `x > 5` → `x`, a strict lower bound of 5; `3 >= x` → `x`, an upper bound of 3.
fn bound<'b, 'a>(e: &'b Expression<'a>) -> Option<(&'b Expression<'a>, Bound)> {
    let Expression::BinaryExpression(b) = e.get_inner_expression() else { return None };
    let number = |e: &Expression| match e.get_inner_expression() {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => match u.argument.get_inner_expression() {
            Expression::NumericLiteral(n) => Some(-n.value),
            _ => None,
        },
        _ => None,
    };
    let (value, flipped) = match (number(&b.left), number(&b.right)) {
        (None, Some(v)) => (v, false),
        (Some(v), None) => (v, true),
        _ => return None,
    };
    let (is_lower, strict) = match (b.operator, flipped) {
        (BinaryOperator::GreaterThan, false) | (BinaryOperator::LessThan, true) => (true, true),
        (BinaryOperator::GreaterEqualThan, false) | (BinaryOperator::LessEqualThan, true) => (true, false),
        (BinaryOperator::LessThan, false) | (BinaryOperator::GreaterThan, true) => (false, true),
        (BinaryOperator::LessEqualThan, false) | (BinaryOperator::GreaterEqualThan, true) => (false, false),
        _ => return None,
    };
    let subject = if flipped { &b.right } else { &b.left };
    Some((subject, Bound { is_lower, strict, value }))
}

/// `a += a + b`: the target repeated inside a compound assignment's right side.
fn misrefactored(cx: &Cx, id: NodeId, a: &AssignmentExpression, out: &mut Vec<Finding>) {
    let Some(operator) = a.operator.to_binary_operator() else { return };
    if matches!(operator, BinaryOperator::BitwiseOR | BinaryOperator::BitwiseAnd) || a.operator == AssignmentOperator::Assign {
        return;
    }
    let Expression::BinaryExpression(b) = a.right.get_inner_expression() else { return };
    let target = a.left.span().source_text(cx.text());
    if b.operator == operator && b.left.get_inner_expression().span().source_text(cx.text()) == target && super::is_pure(cx, &b.left) {
        let op = operator.as_str();
        let message =
            format!("`{target} {op}= {target} {op} …` applies `{target}` twice; write `{target} {op}= …` or `{target} = {target} {op} …`");
        out.push(cx.finding(&MISREFACTORED_ASSIGN_OP, id, message));
    }
}

/// An expression statement whose value is thrown away and whose evaluation changes nothing.
fn unused_expression(cx: &Cx, id: NodeId, e: &Expression, out: &mut Vec<Finding>) {
    let e = e.get_inner_expression();
    // A bare property read may run a getter on purpose, as `el.offsetHeight;` forces a layout.
    let member =
        matches!(e, Expression::StaticMemberExpression(_) | Expression::ComputedMemberExpression(_) | Expression::ChainExpression(_));
    if member || matches!(e, Expression::StringLiteral(_) | Expression::TemplateLiteral(_)) || !inert(e) || is_missing_return(cx, id) {
        return;
    }
    let message = format!("`{}` is computed and thrown away", e.span().source_text(cx.text()));
    out.push(cx.finding(&UNUSED_EXPRESSION_STATEMENT, id, message));
}

/// The last statement of a callback's body: a value meant as its result, which the rules about
/// callbacks that never return already report.
fn is_missing_return(cx: &Cx, statement: NodeId) -> bool {
    let (body, AstKind::FunctionBody(f)) = cx.parent(statement) else { return false };
    let last = f.statements.last().is_some_and(|s| s.span() == cx.semantic.nodes().kind(statement).span());
    last && cx.is_callback(cx.parent(body).0)
}

/// Whether evaluating an expression can have no effect: no call, assignment, `await` or `delete`.
fn inert(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::Identifier(_)
        | Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::ThisExpression(_) => true,
        Expression::StaticMemberExpression(m) => inert(&m.object),
        Expression::ComputedMemberExpression(m) => inert(&m.object) && inert(&m.expression),
        Expression::BinaryExpression(b) => inert(&b.left) && inert(&b.right),
        Expression::LogicalExpression(l) => inert(&l.left) && inert(&l.right),
        Expression::ConditionalExpression(c) => inert(&c.test) && inert(&c.consequent) && inert(&c.alternate),
        Expression::UnaryExpression(u) => !matches!(u.operator, UnaryOperator::Delete | UnaryOperator::Void) && inert(&u.argument),
        _ => false,
    }
}
