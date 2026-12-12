//! Engine 4, regex automata: patterns that cannot work as written, and regex state shared between
//! calls. W26 fills the engine; each rule reports its `FlowKind`.

use super::flow_rule;

flow_rule!(
    BROKEN_REGEX,
    "broken-regex",
    BrokenRegex,
    P1,
    Correctness,
    Local,
    "A regex that cannot work as written: an empty class `[]`, a backreference to a group that cannot have matched, a surrogate pair split without the `u` flag, or `new RegExp('\\d')` whose escape the string ate",
    "fix the pattern: add the `u` flag, double the backslash in the string, or remove the dead part"
);

flow_rule!(
    STATEFUL_REGEX_LASTINDEX,
    "stateful-regex-lastindex",
    StatefulRegexLastindex,
    P2,
    Correctness,
    Local,
    "A `g` or `y` regex kept in a module or a field and used with `test` or `exec` without resetting `lastIndex`: each call starts where the last one stopped",
    "create the regex where it is used, drop the `g` flag, or reset `lastIndex = 0`"
);

flow_rule!(
    NON_GLOBAL_REGEX_IN_ALL_METHOD,
    "non-global-regex-in-all-method",
    NonGlobalRegexInAllMethod,
    P1,
    Correctness,
    Local,
    "`s.matchAll(/x/)` or `s.replaceAll(/x/, y)` with a regex without the `g` flag: it throws a `TypeError`",
    "add the `g` flag"
);
