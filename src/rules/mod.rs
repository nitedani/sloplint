pub mod architecture;
pub mod clones;
pub mod hygiene;

use crate::config::Config;
use crate::git::DiffScope;
use crate::ir::{Diagnostic, Severity, Workspace};
use std::collections::HashSet;

pub struct RuleInfo {
    pub id: &'static str,
    pub default_severity: Severity,
    pub source: &'static str,
    pub summary: &'static str,
}

pub const ALL_RULES: &[RuleInfo] = &[
    RuleInfo {
        id: "module-cycle",
        default_severity: Severity::Error,
        source: "deslop-please",
        summary: "Circular runtime imports between workspace modules",
    },
    RuleInfo {
        id: "tangle",
        default_severity: Severity::Warn,
        source: "deslop-please",
        summary: "Parent and child directories mutually depend on each other",
    },
    RuleInfo {
        id: "field-leak",
        default_severity: Severity::Warn,
        source: "deslop-please",
        summary: "Internal `_field` accessed across multiple external modules",
    },
    RuleInfo {
        id: "shallow-module",
        default_severity: Severity::Warn,
        source: "deslop-please",
        summary: "Wide export surface made of tiny pass-through functions",
    },
    RuleInfo {
        id: "time-in-test",
        default_severity: Severity::Error,
        source: "deslop-please",
        summary: "Wall-clock sleep/setTimeout delay in tests instead of signal or fake clock",
    },
    RuleInfo {
        id: "unused-export",
        default_severity: Severity::Error,
        source: "deslop-js",
        summary: "Exported symbol in an internal module never imported anywhere",
    },
    RuleInfo {
        id: "identity-wrapper",
        default_severity: Severity::Error,
        source: "deslop-js",
        summary: "Pass-through wrapper that only forwards its arguments unchanged",
    },
    RuleInfo {
        id: "duplicate-blocks",
        default_severity: Severity::Error,
        source: "deslop-js",
        summary: "Structurally duplicated code block (normalized AST clone)",
    },
    RuleInfo {
        id: "complex-function",
        default_severity: Severity::Error,
        source: "deslop-js",
        summary: "High cognitive complexity, deep control-flow nesting, or oversized function",
    },
    RuleInfo {
        id: "ts-escape-hatch",
        default_severity: Severity::Error,
        source: "deslop-js",
        summary: "TypeScript type escape hatch (`any`, `as any`, `as unknown as`, `@ts-ignore`)",
    },
    RuleInfo {
        id: "fail-open-catch",
        default_severity: Severity::Error,
        source: "deslop-GPT",
        summary: "Empty or silent fail-open catch/except block hiding internal errors",
    },
    RuleInfo {
        id: "test-bloat",
        default_severity: Severity::Warn,
        source: "deslop-GPT",
        summary: "Assertion-free test or tautological assertion (`expect(true).toBe(true)`)",
    },
    RuleInfo {
        id: "mutating-query",
        default_severity: Severity::Warn,
        source: "desloppify",
        summary: "Query-named function (`get*`/`is*`/`has*`/`waitFor*`) mutating object state",
    },
    RuleInfo {
        id: "comment-slop",
        default_severity: Severity::Warn,
        source: "desloppify",
        summary: "Diff-narration comment ('now', 'instead of', 'no longer') or bare ignore directive",
    },
];

pub fn run_all(
    ws: &Workspace,
    cfg: &Config,
    diff: Option<&DiffScope>,
    allow: &HashSet<String>,
) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    architecture::run(ws, cfg, diff, &mut diags);
    hygiene::run(ws, cfg, diff, &mut diags);
    clones::run(ws, cfg, diff, &mut diags);

    diags.retain(|d| {
        if !cfg.rule_enabled(d.rule) {
            return false;
        }
        if allow.contains(&d.fingerprint) {
            return false;
        }
        if let Some(file) = ws.files.get(&d.file)
            && d.rule != "comment-slop"
            && file.is_suppressed(d.rule, d.line)
        {
            return false;
        }
        true
    });

    diags.sort_by(|a, b| {
        b.severity
            .cmp(&a.severity)
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.rule.cmp(b.rule))
    });
    diags
}
