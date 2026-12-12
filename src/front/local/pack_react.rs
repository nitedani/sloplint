//! Pack D, promises, React and JSX: one walk over a file's nodes, a rule per arm. W25 writes the arms.

use super::Cx;
use crate::finding::Finding;
use crate::rules::pack_rule;

pack_rule!(
    PROMISE_EXECUTOR_RETURN,
    "promise-executor-return",
    React,
    P1,
    Async,
    Local,
    "`new Promise((resolve) => value)` returning a value from the executor: the value is ignored",
    "call `resolve(value)`"
);

pack_rule!(
    AWAIT_INSIDE_PROMISE_COMBINATOR,
    "await-inside-promise-combinator",
    React,
    P2,
    Async,
    Local,
    "`Promise.all([await a(), await b()])`: the awaits run one after the other before `all` sees them",
    "pass the promises: `Promise.all([a(), b()])`"
);

pack_rule!(
    PROMISE_FINALLY_RETURN_VALUE,
    "promise-finally-return-value",
    React,
    P1,
    Async,
    Local,
    "`.finally(() => value)`: the callback's return value is ignored, and the promise keeps the earlier result",
    "return the value from `.then`, or leave `finally` for cleanup"
);

pack_rule!(
    INVALID_PROMISE_COMBINATOR_ARGS,
    "invalid-promise-combinator-args",
    React,
    P1,
    Async,
    Local,
    "`Promise.all(a, b)` or `Promise.race(p)` with arguments that are not one iterable of promises, in a file the checker does not check",
    "pass one array: `Promise.all([a, b])`"
);

pack_rule!(
    ACCIDENTAL_THENABLE_PROPERTY,
    "accidental-thenable-property",
    React,
    P1,
    Async,
    Shape,
    "An object or class with a `then` method that is not a promise: `await` and `resolve` call it",
    "rename the method"
);

pack_rule!(
    UNSTABLE_NESTED_COMPONENT,
    "unstable-nested-component",
    React,
    P1,
    Lifecycle,
    Local,
    "A component defined inside another component's body: each render creates a new type, so React remounts it and loses its state",
    "move the component to module level"
);

pack_rule!(
    LEAKED_JSX_RENDER_VALUE,
    "leaked-jsx-render-value",
    React,
    P1,
    Correctness,
    Local,
    "`{count && <List />}` with a number or string on the left: `0` or `''` is rendered",
    "test a boolean: `{count > 0 && <List />}`"
);

pack_rule!(
    ARRAY_INDEX_AS_JSX_KEY,
    "array-index-as-jsx-key",
    React,
    P2,
    Lifecycle,
    Local,
    "`key={index}` on a list that is reordered, filtered or prepended: React keeps the wrong item's state",
    "key by a stable id of the item"
);

pack_rule!(
    DUPLICATE_JSX_PROP,
    "duplicate-jsx-prop",
    React,
    P1,
    Correctness,
    Local,
    "Two props with one name on an element, or a prop followed by a spread that overrides it",
    "remove one, or put the spread first"
);

pack_rule!(
    VOID_DOM_ELEMENT_WITH_CHILDREN,
    "void-dom-element-with-children",
    React,
    P1,
    Correctness,
    Local,
    "`<img>`, `<input>` or `<br>` with children or `dangerouslySetInnerHTML`: React throws",
    "remove the children"
);

pack_rule!(
    UNSTABLE_MEMO_OR_CONTEXT_PROP,
    "unstable-memo-or-context-prop",
    React,
    P2,
    Lifecycle,
    Shape,
    "An object, array or function created during render passed to a memoized component or a context provider: every render invalidates it",
    "memoize the value with `useMemo` or `useCallback`"
);

pack_rule!(
    CONTROLLED_INPUT_WITHOUT_HANDLER,
    "controlled-input-without-handler",
    React,
    P2,
    Correctness,
    Local,
    "`<input value={v} />` or `checked={c}` without `onChange` or `readOnly`: the field cannot be edited",
    "add an `onChange` handler, or use `defaultValue`"
);

pack_rule!(
    REACT_BROKEN_OR_DEPRECATED_API,
    "react-broken-or-deprecated-api",
    React,
    P1,
    Lifecycle,
    Local,
    "`ReactDOM.render`, `findDOMNode`, string refs, `componentWillMount` or a `setState` call during render",
    "use `createRoot`, ref objects and the current lifecycle methods"
);

pack_rule!(
    BROKEN_ACCESSIBILITY_MARKUP,
    "broken-accessibility-markup",
    React,
    P2,
    Correctness,
    Local,
    "An `aria-*` attribute that does not exist, a `role` that is not a role, or a role without its required properties",
    "use the attribute and role names of WAI-ARIA, with their required properties"
);

/// The pack's one walk over the file.
pub fn walk(_cx: &Cx, _out: &mut Vec<Finding>) {}
