//! Pack E, tests: how a test file calls its runner. W28 writes the arms.

use super::Cx;
use crate::finding::Finding;
use crate::rules::pack_rule;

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

/// The pack's one walk over the file.
pub fn walk(_cx: &Cx, _out: &mut Vec<Finding>) {}
