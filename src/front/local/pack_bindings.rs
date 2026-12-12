//! Pack A, bindings and control: one walk over a file's nodes, a rule per arm. W27 writes the arms.

use super::Cx;
use crate::finding::Finding;
use crate::rules::pack_rule;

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

pack_rule!(
    MISSING_GETTER_RETURN,
    "missing-getter-return",
    Bindings,
    P1,
    Correctness,
    Local,
    "A getter with a path that ends without `return`: the property reads as `undefined` there",
    "return a value on every path"
);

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
pub fn walk(_cx: &Cx, _out: &mut Vec<Finding>) {}
