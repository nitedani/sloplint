//! Pack B, operators and built-ins: one walk over a file's nodes, a rule per arm. W27 writes the arms.

use super::Cx;
use crate::finding::Finding;
use crate::rules::pack_rule;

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
pub fn walk(_cx: &Cx, _out: &mut Vec<Finding>) {}
