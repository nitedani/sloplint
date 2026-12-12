use crate::config::Config;
use crate::git::DiffScope;
use crate::ir::{Confidence, Diagnostic, FileFacts, Severity, Workspace};
use std::collections::{HashMap, HashSet};

pub fn run(
    ws: &Workspace,
    cfg: &Config,
    diff: Option<&DiffScope>,
    out: &mut Vec<Diagnostic>,
) {
    if cfg.rule_enabled("unused-export") {
        check_unused_exports(ws, diff, out);
    }
    for (rel, f) in &ws.files {
        if let Some(d) = diff
            && !d.touches_file(rel)
        {
            continue;
        }
        if cfg.rule_enabled("identity-wrapper") {
            check_identity_wrappers(f, diff, out);
        }
        if cfg.rule_enabled("complex-function") {
            check_complex_functions(f, cfg, diff, out);
        }
        if cfg.rule_enabled("ts-escape-hatch") {
            check_escape_hatches(f, diff, out);
        }
        if cfg.rule_enabled("fail-open-catch") {
            check_fail_open_catches(f, diff, out);
        }
        if cfg.rule_enabled("time-in-test") {
            check_time_in_test(f, diff, out);
        }
        if cfg.rule_enabled("test-bloat") {
            check_test_bloat(f, diff, out);
        }
        if cfg.rule_enabled("mutating-query") {
            check_mutating_queries(f, diff, out);
        }
        if cfg.rule_enabled("comment-slop") {
            check_comment_slop(f, diff, out);
        }
    }
}

fn check_unused_exports(ws: &Workspace, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    // Build reverse map: target_file -> (has_star_import, explicitly_imported_names, importing_files)
    let mut star_imported: HashSet<&str> = HashSet::new();
    let mut imported_names: HashMap<&str, HashSet<&str>> = HashMap::new();
    let mut importers: HashMap<&str, Vec<&str>> = HashMap::new();

    for (src, f) in &ws.files {
        for imp in &f.imports {
            let Some(target) = imp.resolved.as_deref() else {
                continue;
            };
            importers.entry(target).or_default().push(src.as_str());
            for n in &imp.names {
                if n == "*" {
                    star_imported.insert(target);
                } else {
                    imported_names.entry(target).or_default().insert(n.as_str());
                }
            }
        }
    }

    // Build global set of referenced identifiers per file for secondary verification
    // (handles barrel re-exports, Rust `use crate::foo::*`, Python `import mod`).
    let mut global_ref_files: HashMap<&str, usize> = HashMap::new();
    for f in ws.files.values() {
        for r in &f.referenced_names {
            *global_ref_files.entry(r.as_str()).or_insert(0) += 1;
        }
    }

    for (rel, f) in &ws.files {
        // Entry points, test files, and files with no other sibling modules in the workspace are public surfaces.
        if f.is_test || f.is_entry || ws.files.len() < 2 {
            continue;
        }
        if let Some(d) = diff
            && !d.touches_file(rel)
        {
            continue;
        }
        if star_imported.contains(rel.as_str()) {
            continue;
        }
        let explicitly = imported_names.get(rel.as_str());
        for exp in &f.exports {
            if exp.name == "default" || exp.is_reexport {
                continue;
            }
            if let Some(d) = diff
                && !d.touches_line(rel, exp.line)
            {
                continue;
            }
            let used_by_import = explicitly.is_some_and(|set| set.contains(exp.name.as_str()));
            if used_by_import {
                continue;
            }
            // If referenced in at least one OTHER file (e.g. via path alias or dynamic lookup), skip to stay high-confidence.
            let ref_count = global_ref_files.get(exp.name.as_str()).copied().unwrap_or(0);
            let in_self = usize::from(f.referenced_names.contains(&exp.name));
            if ref_count > in_self {
                continue;
            }
            let fp = Diagnostic::make_fingerprint("unused-export", rel, &exp.name);
            out.push(Diagnostic {
                rule: "unused-export",
                severity: Severity::Error,
                confidence: Confidence::High,
                file: rel.clone(),
                line: exp.line,
                col: 1,
                message: format!(
                    "exported {} `{}` is never imported or referenced in any other file",
                    exp.kind, exp.name
                ),
                help: "remove the dead export (or drop `export`/`pub` if only used internally)".into(),
                notes: Vec::new(),
                fingerprint: fp,
            });
        }
    }
}

fn check_identity_wrappers(f: &FileFacts, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    if f.is_test {
        return;
    }
    for func in &f.functions {
        let Some(target) = &func.delegates_to else {
            continue;
        };
        if func.name.is_empty() || func.owner_type.is_some() {
            continue;
        }
        if let Some(d) = diff
            && !d.touches_span(&f.rel_path, func.line, func.end_line)
        {
            continue;
        }
        let fp = Diagnostic::make_fingerprint("identity-wrapper", &f.rel_path, &func.name);
        out.push(Diagnostic {
            rule: "identity-wrapper",
            severity: Severity::Error,
            confidence: Confidence::High,
            file: f.rel_path.clone(),
            line: func.line,
            col: 1,
            message: format!(
                "`{}` is a pass-through identity wrapper around `{target}({})`",
                func.name,
                func.params.join(", ")
            ),
            help: format!("call `{target}` directly (or re-export it) instead of wrapping it with zero added behavior"),
            notes: Vec::new(),
            fingerprint: fp,
        });
    }
}

fn check_complex_functions(
    f: &FileFacts,
    cfg: &Config,
    diff: Option<&DiffScope>,
    out: &mut Vec<Diagnostic>,
) {
    if f.is_test {
        return;
    }
    for func in &f.functions {
        if func.is_test || func.name.is_empty() {
            continue;
        }
        if let Some(d) = diff
            && !d.touches_span(&f.rel_path, func.line, func.end_line)
        {
            continue;
        }
        let is_err = func.cognitive >= cfg.max_cognitive_error
            || func.max_nesting >= cfg.max_nesting_error;
        let is_warn = func.cognitive >= cfg.max_cognitive_warn
            || func.max_nesting >= cfg.max_nesting_warn
            || func.body_lines >= cfg.max_fn_lines;
        if !is_err && !is_warn {
            continue;
        }
        let severity = if is_err { Severity::Error } else { Severity::Warn };
        let confidence = if is_err {
            Confidence::High
        } else {
            Confidence::Medium
        };
        let label = match &func.owner_type {
            Some(ty) => format!("{ty}.{}", func.name),
            None => func.name.clone(),
        };
        let fp = Diagnostic::make_fingerprint("complex-function", &f.rel_path, &label);
        out.push(Diagnostic {
            rule: "complex-function",
            severity,
            confidence,
            file: f.rel_path.clone(),
            line: func.line,
            col: 1,
            message: format!(
                "`{label}` is overly complex (cognitive={}, max_nesting={}, lines={})",
                func.cognitive, func.max_nesting, func.body_lines
            ),
            help: "flatten control flow with early returns/guard clauses or extract cohesive sub-operations".into(),
            notes: Vec::new(),
            fingerprint: fp,
        });
    }
}

fn check_escape_hatches(f: &FileFacts, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    if f.is_test {
        return;
    }
    for esc in &f.escape_hatches {
        if let Some(d) = diff
            && !d.touches_line(&f.rel_path, esc.line)
        {
            continue;
        }
        let fp = Diagnostic::make_fingerprint(
            "ts-escape-hatch",
            &f.rel_path,
            &format!("{}:{}", esc.kind, esc.line),
        );
        out.push(Diagnostic {
            rule: "ts-escape-hatch",
            severity: Severity::Error,
            confidence: Confidence::High,
            file: f.rel_path.clone(),
            line: esc.line,
            col: esc.col,
            message: format!("TypeScript escape hatch {} bypasses type safety", esc.kind),
            help: "narrow with `unknown` + a type guard or fix the underlying type instead of silencing the compiler".into(),
            notes: Vec::new(),
            fingerprint: fp,
        });
    }
}

fn check_fail_open_catches(f: &FileFacts, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    if f.is_test {
        return;
    }
    for c in &f.catches {
        if !c.is_empty && !c.is_fail_open {
            continue;
        }
        if let Some(d) = diff
            && !d.touches_line(&f.rel_path, c.line)
        {
            continue;
        }
        let msg = if c.is_empty {
            "empty catch/except block silently swallows errors"
        } else {
            "fail-open catch/except block silently returns a fallback value without logging or rethrowing"
        };
        let fp = Diagnostic::make_fingerprint("fail-open-catch", &f.rel_path, &c.line.to_string());
        out.push(Diagnostic {
            rule: "fail-open-catch",
            severity: Severity::Error,
            confidence: Confidence::High,
            file: f.rel_path.clone(),
            line: c.line,
            col: 1,
            message: msg.into(),
            help: "fail visibly by rethrowing or narrowing the caught error class; if ignoring is intentional, document why in a comment inside the catch block".into(),
            notes: Vec::new(),
            fingerprint: fp,
        });
    }
}

fn check_time_in_test(f: &FileFacts, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    if !f.is_test || f.uses_fake_timers {
        return;
    }
    for tc in &f.time_calls {
        if let Some(d) = diff
            && !d.touches_line(&f.rel_path, tc.line)
        {
            continue;
        }
        let fp = Diagnostic::make_fingerprint(
            "time-in-test",
            &f.rel_path,
            &format!("{}:{}", tc.callee, tc.line),
        );
        out.push(Diagnostic {
            rule: "time-in-test",
            severity: Severity::Error,
            confidence: Confidence::High,
            file: f.rel_path.clone(),
            line: tc.line,
            col: tc.col,
            message: format!("wall-clock sleep `{}` in test causes flakiness and slowness", tc.callee),
            help: "wait deterministically on the real event/promise/condition or inject a controllable fake clock".into(),
            notes: Vec::new(),
            fingerprint: fp,
        });
    }
}

fn check_test_bloat(f: &FileFacts, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    if !f.is_test {
        return;
    }
    for func in &f.functions {
        if !func.is_test {
            continue;
        }
        if let Some(d) = diff
            && !d.touches_span(&f.rel_path, func.line, func.end_line)
        {
            continue;
        }
        if func.has_tautology {
            let fp = Diagnostic::make_fingerprint("test-bloat", &f.rel_path, &format!("tautology:{}", func.name));
            out.push(Diagnostic {
                rule: "test-bloat",
                severity: Severity::Warn,
                confidence: Confidence::High,
                file: f.rel_path.clone(),
                line: func.line,
                col: 1,
                message: format!("test `{}` contains a tautological assertion (always passes)", func.name),
                help: "assert an independent behavioral outcome rather than a constant tautology".into(),
                notes: Vec::new(),
                fingerprint: fp,
            });
        } else if func.assertion_count == 0 && func.body_lines >= 3 {
            let fp = Diagnostic::make_fingerprint("test-bloat", &f.rel_path, &format!("no-assert:{}", func.name));
            out.push(Diagnostic {
                rule: "test-bloat",
                severity: Severity::Warn,
                confidence: Confidence::Medium,
                file: f.rel_path.clone(),
                line: func.line,
                col: 1,
                message: format!("test `{}` has no assertions (verification theater)", func.name),
                help: "assert the observable contract or delete the test if it proves nothing independently".into(),
                notes: Vec::new(),
                fingerprint: fp,
            });
        }
    }
}

fn check_mutating_queries(f: &FileFacts, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    if f.is_test {
        return;
    }
    for func in &f.functions {
        if !func.mutates_state || func.name.is_empty() {
            continue;
        }
        let n = func.name.as_str();
        let is_query_name = (n.starts_with("get") && n.len() > 3 && n.as_bytes()[3].is_ascii_uppercase())
            || (n.starts_with("is") && n.len() > 2 && n.as_bytes()[2].is_ascii_uppercase())
            || (n.starts_with("has") && n.len() > 3 && n.as_bytes()[3].is_ascii_uppercase())
            || (n.starts_with("can") && n.len() > 3 && n.as_bytes()[3].is_ascii_uppercase())
            || n.starts_with("get_")
            || n.starts_with("is_")
            || n.starts_with("has_")
            || n.starts_with("waitFor");
        if !is_query_name {
            continue;
        }
        // Ignore obvious lazy-init names like `getOrCreate*`.
        if n.starts_with("getOrCreate") || n.starts_with("get_or_create") || n.starts_with("getOrInit") {
            continue;
        }
        if let Some(d) = diff
            && !d.touches_span(&f.rel_path, func.line, func.end_line)
        {
            continue;
        }
        let fp = Diagnostic::make_fingerprint("mutating-query", &f.rel_path, n);
        out.push(Diagnostic {
            rule: "mutating-query",
            severity: Severity::Warn,
            confidence: Confidence::Medium,
            file: f.rel_path.clone(),
            line: func.line,
            col: 1,
            message: format!("query-named function `{n}` mutates receiver state"),
            help: "separate query from command, or rename to reflect the side effect (e.g. `ensure*`, `take*`, `consume*`)".into(),
            notes: Vec::new(),
            fingerprint: fp,
        });
    }
}

fn check_comment_slop(f: &FileFacts, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    // 1. Bare suppression comments without a reason (anti-gaming).
    for sup in &f.suppressions {
        if sup.has_reason {
            continue;
        }
        if let Some(d) = diff
            && !d.touches_line(&f.rel_path, sup.line)
        {
            continue;
        }
        let fp = Diagnostic::make_fingerprint("comment-slop", &f.rel_path, &format!("bare-ignore:{}", sup.line));
        out.push(Diagnostic {
            rule: "comment-slop",
            severity: Severity::Warn,
            confidence: Confidence::High,
            file: f.rel_path.clone(),
            line: sup.line,
            col: 1,
            message: "bare `sloplint-ignore` directive without an explanation".into(),
            help: "fix the underlying issue, or write `sloplint-ignore <rule>: <specific reason>`".into(),
            notes: Vec::new(),
            fingerprint: fp,
        });
    }

    // 2. Diff-narration comments comparing with old code ("now ...", "instead of ...", "no longer ...").
    for c in &f.comments {
        if let Some(d) = diff
            && !d.touches_line(&f.rel_path, c.line)
        {
            continue;
        }
        let lower = c.text.to_ascii_lowercase();
        if lower.contains("sloplint-ignore") || lower.contains("todo") || lower.contains("fixme") {
            continue;
        }
        let hit = [
            " no longer ",
            " previously ",
            " used to ",
            " now returns ",
            " now uses ",
            " now checks ",
            " now handles ",
        ]
        .iter()
        .find(|&&pat| lower.contains(pat));
        if let Some(&pat) = hit {
            let fp = Diagnostic::make_fingerprint("comment-slop", &f.rel_path, &format!("narration:{}", c.line));
            out.push(Diagnostic {
                rule: "comment-slop",
                severity: Severity::Warn,
                confidence: Confidence::Medium,
                file: f.rel_path.clone(),
                line: c.line,
                col: c.col,
                message: format!("diff-narration comment (`{}`) compares with old code", pat.trim()),
                help: "state the present invariant or non-obvious constraint in one plain line without referencing past edits".into(),
                notes: Vec::new(),
                fingerprint: fp,
            });
        }
    }
}
