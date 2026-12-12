//! Packs C and E: every rule has corpus cases on both sides, and the provider tokens no corpus file
//! may hold, because a committed token is the leak `hardcoded-secret` reports, are built at run time.

mod support;

use std::path::Path;
use support::{json, rules, slopzero, write};

const RULES: &[&str] = &[
    "accumulating-spread-in-loop",
    "concurrent-snapshot-without-local-context",
    "conditional-expect-in-test",
    "const-enum-hazard",
    "duplicate-test-title-or-hook",
    "export-or-hoisting-bug-in-test",
    "hardcoded-secret",
    "invalid-describe-callback",
    "invalid-expect-call",
    "library-process-exit",
    "missing-or-invalid-named-import",
    "mutable-esm-export",
    "non-null-asserted-chain-or-coalesce",
    "self-import",
    "standalone-expect-outside-test",
    "test-return-and-done-antipattern",
    "trojan-bidi-or-invisible-char",
    "type-only-import-export-leak",
    "unawaited-async-assertion",
    "unbound-this-in-function",
    "undeclared-package-dependency",
    "unsafe-declaration-merging",
    "unsafe-iframe-sandbox",
    "unused-private-class-member",
];

#[test]
fn every_rule_is_registered_and_has_corpus_cases_on_both_sides() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let listed = String::from_utf8(slopzero(&corpus, &["--list-rules"]).stdout).unwrap();
    for id in RULES {
        assert!(listed.lines().any(|l| l.split_whitespace().next() == Some(id)), "`{id}` is not registered");
        for side in ["tp", "fp"] {
            let cases = std::fs::read_dir(corpus.join(id).join(side)).map_or(0, Iterator::count);
            assert!(cases > 0, "`{id}` has no {side}/ corpus case");
        }
    }
}

/// `prefix` and a body of `length` characters that reads as random.
fn token(prefix: &str, length: usize) -> String {
    const RANDOM: &str = "Q7h2Kx9LmZp4R8tBvN3cW6yJ5dF1gS0aUeHkPq";
    format!("{prefix}{}", RANDOM.chars().cycle().take(length).collect::<String>())
}

fn secrets(source: &str) -> Vec<String> {
    let td = tempfile::tempdir().unwrap();
    write(td.path(), "config.ts", &format!("export const token = '{source}'\n"));
    rules(&json(td.path(), &["--only", "hardcoded-secret", "--fail-on", "none"]).1)
}

#[test]
fn issued_provider_tokens_are_reported() {
    let formats = [("ghp_", 36), ("github_pat_", 82), ("sk_live_", 24), ("rk_live_", 99), ("xoxb-", 50), ("npm_", 36), ("glpat-", 20)];
    for (prefix, length) in formats {
        assert_eq!(secrets(&token(prefix, length)), ["hardcoded-secret"], "{prefix}");
    }
}

#[test]
fn a_body_of_another_length_is_another_format() {
    assert_eq!(secrets(&token("ghp_", 37)), Vec::<String>::new());
    assert_eq!(secrets(&token("ghp_", 35)), Vec::<String>::new());
}

#[test]
fn a_placeholder_body_is_no_token() {
    assert_eq!(secrets(&format!("ghp_{}", "x".repeat(36))), Vec::<String>::new());
    assert_eq!(secrets(&format!("sk_live_{}", "0123456789".repeat(3))), Vec::<String>::new());
}
