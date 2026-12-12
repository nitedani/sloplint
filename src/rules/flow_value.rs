//! Engine 1, values: what the value domain proves about nullability, falsy sets, prototype keys,
//! numbers, text shape and allocation origin. W22 fills the domain; each rule reports its `FlowKind`.

use super::{Category, Lane, Priority, Rule, Run, flow_rule};
use crate::finding::Finding;
use crate::model::{FlowKind, Program};

flow_rule!(
    FALSY_CAUGHT_VALUE,
    "falsy-caught-value",
    FalsyCaughtValue,
    P2,
    Errors,
    Local,
    "`catch (e) { … }` then `if (e)`, or `.catch((e) => e && …)`: a thrown `null`, `0` or `''` takes the branch meant for \"nothing was thrown\"",
    "record that the handler ran in a boolean of its own, or test `e !== undefined`"
);

flow_rule!(
    MEANINGFUL_FALSY_CONFLATION,
    "meaningful-falsy-conflation",
    MeaningfulFalsyConflation,
    P3,
    Correctness,
    Local,
    "`if (!value)` on a value the code sets to two different falsy constants on purpose (`null` for absent, `''` or `0` for empty), so both take one branch",
    "test the case you mean: `value === null`, `value === ''` or `value === 0`"
);

flow_rule!(
    PROTOTYPE_CHAIN_LOOKUP,
    "prototype-chain-lookup",
    PrototypeChainLookup,
    P2,
    Correctness,
    Local,
    "`table[key]`, `key in table` or `table.hasOwnProperty(k)` on a plain object used as a dictionary, with a key from input: `constructor` and `__proto__` read as present",
    "use a `Map`, an `Object.create(null)` object, or check `Object.hasOwn(table, key)` first"
);

flow_rule!(
    NUMERIC_CONTRACT_VIOLATION,
    "numeric-contract-violation",
    NumericContractViolation,
    P2,
    Correctness,
    Local,
    "A value that can be `NaN`, `0`, negative or fractional on some path reaching an argument that requires otherwise: `process.kill(pid)` with `pid = Number('')`, `setTimeout(f, NaN)`, `new Array(-1)`",
    "check the number before the call: `Number.isInteger(n) && n > 0`"
);

flow_rule!(
    NULL_DEREF_ON_FEASIBLE_PATH,
    "null-deref-on-feasible-path",
    NullDerefOnFeasiblePath,
    P1,
    Correctness,
    Local,
    "`if (x == null) log(…)` that neither returns nor assigns, then `x.y`: the function's own test shows the value can be absent where it is dereferenced",
    "return or assign in the branch that found it absent, or read it with `?.`"
);

flow_rule!(
    LOSSY_SPLIT_INDEX,
    "lossy-split-index",
    LossySplitIndex,
    P3,
    Correctness,
    Local,
    "`url.split('#')[1]`, `path.split('.').pop()` or `.at(-1)` on text whose grammar allows the separator zero times or more than once: `'#a#b'` gives `'a'`, not `'a#b'`",
    "split once with `indexOf`/`slice`, or use the parser for the grammar (`new URL`, `path.extname`)"
);

flow_rule!(
    PARTIAL_FUNCTION_ON_EXTERNAL_TEXT,
    "partial-function-on-external-text",
    PartialFunctionOnExternalText,
    P2,
    Errors,
    Local,
    "`decodeURIComponent(param)`, `new URL(value)` or `atob(header)` on text from a request, a URL or a file, with no handler between the throw and an exported entry point: one `%` crashes it",
    "catch the error where the text arrives, or check it first (`URL.canParse`)"
);

flow_rule!(
    SHARED_CONSTANT_MUTATION,
    "shared-constant-mutation",
    SharedConstantMutation,
    P1,
    Correctness,
    Local,
    "`DEFAULTS.list.push(x)` or `CONFIG.mode = m` inside a function, on an object a module-level literal allocated: every later call sees the change",
    "copy before changing (`{ ...DEFAULTS }`, `[...LIST]`), or freeze the constant"
);

flow_rule!(
    ERROR_ENUMERATION_LOSS,
    "error-enumeration-loss",
    ErrorEnumerationLoss,
    P2,
    Errors,
    Local,
    "`JSON.stringify(err)`, `{ ...err }` or `Object.assign({}, err)` on an `Error`: `message`, `stack` and `cause` are not enumerable and are lost",
    "copy `message`, `stack` and `cause` by name, or serialize with a replacer"
);

flow_rule!(
    EXPLICIT_UNDEFINED_OVERRIDE,
    "explicit-undefined-override",
    ExplicitUndefinedOverride,
    P3,
    Correctness,
    Local,
    "`{ ...stored, ...patch }` where `patch` writes a field as `undefined` on some path: the stored value is erased, not kept",
    "drop the `undefined` fields from `patch` before the spread"
);

flow_rule!(
    LOSSY_JSON_STRINGIFY,
    "lossy-json-stringify",
    LossyJsonStringify,
    P2,
    Correctness,
    Local,
    "`JSON.stringify(value)` without a replacer on a value holding a `Map`, `Set` or `bigint`: maps and sets become `{}` and a `bigint` throws",
    "convert the collections first (`Object.fromEntries(map)`, `[...set]`), or pass a replacer"
);

flow_rule!(
    INVALID_LOOP_DIRECTION,
    "invalid-loop-direction",
    InvalidLoopDirection,
    P1,
    Correctness,
    Local,
    "`for (let i = 0; i < n; i--)`: the step moves the counter away from the only bound, so the loop never ends or never runs",
    "step toward the bound: `i++` for `i < n`, `i--` for `i >= 0`"
);

flow_rule!(
    UNMODIFIED_LOOP_CONDITION,
    "unmodified-loop-condition",
    UnmodifiedLoopCondition,
    P1,
    Correctness,
    Local,
    "`while (node)` whose body never writes `node` or anything a call in it could change, and has no exit: the loop never ends",
    "advance the variable in the body (`node = node.next`), or exit with `break`"
);

flow_rule!(
    SINGLE_ITERATION_LOOP,
    "single-iteration-loop",
    SingleIterationLoop,
    P2,
    Correctness,
    Local,
    "A loop whose body returns, throws or breaks on every path, so it never reaches its second iteration",
    "write it as an `if`, or move the exit under the condition that should end the loop"
);

flow_rule!(
    LOOP_MUTATION_INDEX_SKIP,
    "loop-mutation-index-skip",
    LoopMutationIndexSkip,
    P1,
    Correctness,
    Local,
    "`for (let i = 0; i < xs.length; i++) if (bad(xs[i])) xs.splice(i, 1)`: removing an element shifts the next one into `i`, and the loop skips it",
    "loop backwards, decrement `i` after the removal, or build a new array with `filter`"
);

flow_rule!(
    UNASSIGNED_VARIABLE_READ,
    "unassigned-variable-read",
    UnassignedVariableRead,
    P1,
    Correctness,
    Local,
    "`let total; for (…) total += x`: a variable read on a path where nothing has assigned it, so it is `undefined`",
    "initialize the variable where it is declared"
);

flow_rule!(
    DEAD_OVERWRITE_BEFORE_READ,
    "dead-overwrite-before-read",
    DeadOverwriteBeforeRead,
    P3,
    Correctness,
    Local,
    "`let x = compute(); x = other()`: a value assigned and overwritten on every path before anything reads it",
    "remove the first assignment, or use its value"
);

flow_rule!(
    UNCONDITIONAL_RECURSION,
    "unconditional-recursion",
    UnconditionalRecursion,
    P1,
    Correctness,
    Local,
    "A function that calls itself, or a getter that reads its own property, on every path from its start: it overflows the stack",
    "add the case that returns without recursing, or read the backing field (`this._x`)"
);

flow_rule!(
    BROKEN_SORT_COMPARATOR,
    "broken-sort-comparator",
    BrokenSortComparator,
    P1,
    Correctness,
    Local,
    "`xs.sort((a, b) => a > b)` or a comparator that never returns a negative number or ignores a parameter: the order depends on the engine",
    "return a negative number, zero or a positive number: `(a, b) => a - b` or `a.localeCompare(b)`"
);

flow_rule!(
    UNCHECKED_INDEX_DEREF,
    "unchecked-index-deref",
    UncheckedIndexDeref,
    P2,
    Correctness,
    Local,
    "`items[0].name`, `map.get(k).value` or `match(s)[1].trim()` with no length, `has` or `undefined` check on the path: the read can be `undefined` where it is dereferenced",
    "check the element first (`if (items.length > 0)`), or read it with `?.`"
);

/// Written out rather than by `flow_rule!`: where it proves a caller relies on the object, it
/// replaces `param-mutation`'s finding on the same write.
pub static ALIASED_INPUT_MUTATION: Rule = Rule {
    id: "aliased-input-mutation",
    summary: "An exported function that deletes, assigns or reorders a field of an argument (`delete options.x`, `Object.assign(opts, …)`), or stores it and changes it later: the caller's object changes under it",
    help: "copy the argument before changing it (`{ ...options }`, `value.slice()`)",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &["param-mutation"],
    suppressible: true,
    max: None,
    run: Run::Program(aliased_input_mutation),
    rewitness: None,
};

fn aliased_input_mutation(program: &Program, out: &mut Vec<Finding>) {
    crate::flow::report::emit(program, FlowKind::AliasedInputMutation, &ALIASED_INPUT_MUTATION, out);
}

flow_rule!(
    NULLABLE_GUARD_GAP_ON_ANY,
    "nullable-guard-gap-on-any",
    NullableGuardGapOnAny,
    P2,
    Correctness,
    Local,
    "`typeof data === 'object'` or `if (data)` used as a guard on an `any` value from `JSON.parse` or a request, then `data.x`: `typeof null` is `'object'`",
    "test `data !== null` as well, or validate the shape before reading it"
);
