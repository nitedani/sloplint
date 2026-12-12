//! The names zeroslop gives a meaning: what asserts, what mutates, what retries, what waits on
//! time and what listens. Every rule reads them from here.

/// Prefixes of calls that fail a test when something is wrong: `expect` matchers, Playwright's
/// waiters and locator checks, Testing Library's throwing queries, `assert*` and checkers.
const ASSERTING_PREFIXES: &[&str] = &[
    "assert",
    "expect",
    "toBe",
    "toHave",
    "toEqual",
    "toStrictEqual",
    "toMatch",
    "toContain",
    "toThrow",
    "toSatisfy",
    "waitFor",
    "getBy",
    "getAllBy",
    "findBy",
    "findAllBy",
    "verify",
    "check",
    "ensure",
    "should",
    "must",
];
/// Objects whose methods all assert: `assert.equal`, `expect.soft`, `should.exist`.
const ASSERTING_ROOTS: &[&str] = &["expect", "assert", "should", "invariant"];

/// Whether a call named `name`, on a chain starting at `root`, asserts.
pub fn asserts(name: &str, root: Option<&str>) -> bool {
    name == "invariant" || root.is_some_and(|r| ASSERTING_ROOTS.contains(&r)) || ASSERTING_PREFIXES.iter().any(|p| name.starts_with(p))
}

/// Methods that change the object they are called on.
const MUTATORS: &[&str] =
    &["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin", "set", "delete", "clear", "add"];

pub fn mutates(method: &str) -> bool {
    MUTATORS.contains(&method)
}

/// Calls that retry what they are given: `retry(fn)`, `pRetry(fn)`, `withRetry(fn)`, `backoff(fn)`.
pub fn retries(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("retry") || lower.contains("backoff")
}

/// Calls that wait on real time, and where their delay argument is.
pub fn waits(name: &str) -> Option<usize> {
    match name {
        "setTimeout" => Some(1),
        "sleep" | "delay" | "waitForTimeout" => Some(0),
        _ => None,
    }
}

/// Calls that replace real timers with fake ones: `vi.useFakeTimers()`, `page.clock.install()`.
pub const FAKE_TIMERS: &[&str] = &["useFakeTimers", "install"];

/// Methods that add an event listener.
pub const LISTENS: &[&str] = &["addEventListener", "on"];

/// The first word of a commit subject that patches rather than builds: `Revert "…"`, `patch: …`.
const PATCH_LEADS: &[&str] = &["patch", "revert"];
/// Words anywhere in a commit subject that patch: `fix: …`, `Add a fallback for …`.
const PATCH_WORDS: &[&str] = &["fix", "fixed", "fixes", "hotfix", "workaround", "fallback", "flaky", "bandaid"];
const PATCH_PHRASES: &[[&str; 2]] = &[["edge", "case"], ["race", "condition"]];

/// Whether a commit subject describes a patch on a defect: a fix, a revert, a workaround.
pub fn patches(subject: &str) -> bool {
    let lower = subject.to_lowercase();
    let words: Vec<&str> = lower.split(|c: char| !c.is_alphanumeric()).filter(|w| !w.is_empty()).collect();
    words.first().is_some_and(|w| PATCH_LEADS.contains(w))
        || words.iter().any(|w| PATCH_WORDS.contains(w))
        || words.windows(2).any(|pair| PATCH_PHRASES.iter().any(|p| p[..] == *pair))
}
