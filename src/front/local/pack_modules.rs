//! Pack C, types and modules, the rules one file's syntax decides: one walk over its nodes, a rule
//! per arm. The rules that need the linked modules are in `rules::pack_modules`. W28 writes the arms.

use super::Cx;
use crate::finding::Finding;
use crate::rules::pack_rule;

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

pack_rule!(
    CONST_ENUM_HAZARD,
    "const-enum-hazard",
    Modules,
    P2,
    Types,
    Shape,
    "An exported `const enum`: under `isolatedModules` and other compilers its members are not inlined and the import fails at runtime",
    "use a plain `enum` or an `as const` object"
);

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

pack_rule!(
    LIBRARY_PROCESS_EXIT,
    "library-process-exit",
    Modules,
    P2,
    Lifecycle,
    Shape,
    "`process.exit()` in a library: it kills the program that imported it",
    "throw an error and let the program decide"
);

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

/// The pack's one walk over the file.
pub fn walk(_cx: &Cx, _out: &mut Vec<Finding>) {}
