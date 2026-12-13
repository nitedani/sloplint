//! A production function that loses an `assert(…)` or `invariant(…)` and gains no other check or
//! `throw` in its place: a contract quietly dropped during a cleanup.
//!
//! A check still holds when it moved into a function of the same package that the function calls,
//! when the parameter it tested now has a declared type that guarantees it, when the function no
//! longer reads the value it tested, or when it became an early `return` or `throw` on that test.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};
use crate::model::{AssertCall, Function, FunctionId, Param, Program, RepoPath};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "deleted-invariant",
    summary: "A production function that loses an `assert(…)`, `assertUsage(…)` or `invariant(…)` with no other check or `throw` in its place",
    help: "restore the check, or move it to where the condition is now guaranteed",
    profile: None,
    priority: Priority::P1,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

/// Declared types that guarantee nothing about a value.
const UNTYPED: &[&str] = &["unknown", "any", "object", "Object", "{}"];

/// Globals a condition reads that say nothing about which value it checks.
const GLOBALS: &[&str] = &["Object", "Array", "Number", "String", "Boolean", "JSON", "Math", "Reflect", "Symbol", "globalThis"];
const KEYWORDS: &[&str] =
    &["null", "undefined", "true", "false", "typeof", "instanceof", "in", "new", "void", "this", "await", "of", "delete"];

/// The checks a function runs, by itself or through what it calls.
#[derive(Default)]
struct Checks<'p> {
    /// Its own checks and those of the callbacks that run as part of it.
    own: Vec<&'p AssertCall>,
    own_throws: usize,
    /// Every check it runs, those of the functions of its package it calls included, however deep.
    all: Vec<&'p AssertCall>,
    throws: usize,
}

impl Checks<'_> {
    fn own_count(&self) -> usize {
        self.own.len() + self.own_throws
    }

    /// The checks it reaches through the functions it calls.
    fn called(&self) -> usize {
        self.all.len() + self.throws - self.own_count()
    }
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    for super::Continued { path, function, id, base_path, before, base_id } in super::same_functions(places) {
        if function.invariants.len() + function.throws as usize >= before.invariants.len() + before.throws as usize {
            continue;
        }
        let (now, then) = (checks(head, id), checks(base, base_id));
        // Checks the function now reaches through its calls stand in for its own; checks a callee
        // lost are that callee's to report.
        let loss = then.own_count().saturating_sub(now.own_count() + now.called().saturating_sub(then.called()));
        if loss == 0 {
            continue;
        }
        let mut kept: Vec<u64> = now.all.iter().map(|a| a.content).collect();
        let mut removed = Vec::new();
        for check in &then.own {
            match kept.iter().position(|c| *c == check.content) {
                Some(i) => drop(kept.swap_remove(i)),
                None => removed.push(*check),
            }
        }
        let text = base.snapshot.text(base_path).map_or("", |t| &t[..]);
        let body = head.snapshot.text(path).map_or("", |t| &t[function.span.start as usize..function.span.end as usize]);
        let typed = narrowed(&before.params, &function.params);
        // Still in place: guaranteed by a parameter's type, over a value the function no longer
        // reads, or turned into an early exit.
        let (excused, mut removed): (Vec<_>, Vec<_>) = removed.into_iter().partition(|a| {
            let call = &text[a.span.start as usize..a.span.end as usize];
            typed.iter().any(|name| mentions(call, name)) || gone(condition(call), body) || guarded(condition(call), body)
        });
        let lost = loss.saturating_sub(excused.len()).min(removed.len());
        if lost == 0 {
            continue;
        }
        // A check rewritten with the same callee is the likelier stand-in, so the others are reported first.
        let added: Vec<&str> =
            now.all.iter().filter(|a| !then.all.iter().any(|b| b.content == a.content)).map(|a| a.callee.as_str()).collect();
        removed.sort_by_key(|a| added.contains(&a.callee.as_str()));
        removed.truncate(lost);
        report((path, base_path), function, &removed, out);
    }
}

/// `removed` are checks of the base function at `base_path`.
fn report((path, base_path): (&RepoPath, &RepoPath), function: &Function, removed: &[&AssertCall], out: &mut Vec<Finding>) {
    let callees: Vec<&str> = removed.iter().map(|a| a.callee.as_str()).collect();
    let message = format!("`{}` lost {} check(s) with nothing in their place: {}", function.label(), removed.len(), callees.join(", "));
    let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, &callees.join(","), message);
    finding.measure = removed.len() as u32;
    finding.witness =
        removed.iter().map(|a| Witness { path: base_path.clone(), span: a.span, note: format!("`{}` at base", a.callee) }).collect();
    out.push(finding);
}

/// The checks `id` runs: its own, its callbacks', and those of every function of its package it reaches.
fn checks(program: &Program, id: FunctionId) -> Checks<'_> {
    let package = |f: FunctionId| program.workspace.package_of(program.function_path(f)).map(|p| p.dir.as_str());
    let home = package(id);
    let mut out = Checks::default();
    let mut counted = BTreeSet::new();
    let mut seen = BTreeSet::from([id]);
    let mut stack = vec![id];
    while let Some(next) = stack.pop() {
        for inner in program.calls.inner[next].iter().filter(|f| counted.insert(**f)) {
            let function = program.function(*inner);
            if next == id {
                out.own.extend(&function.invariants);
                out.own_throws += function.throws as usize;
            }
            out.all.extend(&function.invariants);
            out.throws += function.throws as usize;
            for target in program.calls.targets[*inner].iter().flatten() {
                if package(*target) == home && seen.insert(*target) {
                    stack.push(*target);
                }
            }
        }
    }
    out
}

/// The parameters whose declared type now rules out values the base type let through.
fn narrowed<'p>(before: &[Param], after: &'p [Param]) -> Vec<&'p str> {
    let loose = |p: &Param| p.type_text.as_deref().is_none_or(|t| UNTYPED.contains(&t));
    let nullable = |p: &Param| p.optional || p.type_text.as_deref().is_some_and(|t| t.split('|').any(|u| u == "undefined" || u == "null"));
    after
        .iter()
        .filter_map(|now| {
            let name = now.name.as_deref()?;
            let then = before.iter().find(|p| p.name.as_deref() == Some(name))?;
            let wider = loose(now) || nullable(now) && !nullable(then);
            let changed = now.type_text != then.type_text || nullable(then) && !nullable(now);
            (changed && !wider).then_some(name)
        })
        .collect()
}

/// `text` reads the variable `name`, not a property of that name.
fn mentions(text: &str, name: &str) -> bool {
    let before = |c: char| c.is_alphanumeric() || c == '_' || c == '$' || c == '.';
    let after = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    text.match_indices(name).any(|(i, _)| !text[..i].ends_with(before) && !text[i + name.len()..].starts_with(after))
}

/// The first argument of the call `text`, trimmed.
fn condition(text: &str) -> &str {
    let Some(open) = text.find('(') else { return "" };
    let inner = text[open + 1..].strip_suffix(')').unwrap_or(&text[open + 1..]);
    let (mut depth, mut quote) = (0i32, None);
    for (i, c) in inner.char_indices() {
        match (quote, c) {
            (Some(q), _) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '\'' | '"' | '`') => quote = Some(c),
            (None, '(' | '[' | '{') => depth += 1,
            (None, ')' | ']' | '}') => depth -= 1,
            (None, ',') if depth == 0 => return inner[..i].trim(),
            _ => {}
        }
    }
    inner.trim()
}

/// The identifiers `text` reads outside comments and string literals: `(name, read through a property)`.
fn identifiers(text: &str) -> Vec<(&str, bool)> {
    let mut out = Vec::new();
    let (mut skip_to, mut quote, mut start, mut member): (usize, Option<char>, Option<usize>, bool) = (0, None, None, false);
    for (i, c) in text.char_indices().chain([(text.len(), ' ')]) {
        if i < skip_to {
            continue;
        }
        let word = c.is_alphanumeric() || c == '_' || c == '$';
        if let Some(from) = start.filter(|_| !word) {
            let name = &text[from..i];
            if !name.starts_with(|c: char| c.is_ascii_digit()) && !KEYWORDS.contains(&name) {
                out.push((name, member));
            }
            start = None;
        }
        let rest = &text[i..];
        match (quote, c) {
            (Some(q), _) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '/') if rest.starts_with("//") => skip_to = rest.find('\n').map_or(text.len(), |n| i + n),
            (None, '/') if rest.starts_with("/*") => skip_to = rest.find("*/").map_or(text.len(), |n| i + n + 2),
            (None, '\'' | '"' | '`') => quote = Some(c),
            (None, _) if word && start.is_none() => {
                member = text[..i].trim_end().ends_with('.');
                start = Some(i);
            }
            _ => {}
        }
    }
    out
}

/// The values a condition tests: the variables it reads, not their properties, the functions it
/// calls or globals.
fn subjects(condition: &str) -> Vec<&str> {
    let called = |name: &str| condition[name.as_ptr() as usize - condition.as_ptr() as usize + name.len()..].trim_start().starts_with('(');
    let read = identifiers(condition).into_iter().filter(|(name, member)| !member && !GLOBALS.contains(name) && !called(name));
    read.map(|(name, _)| name).collect()
}

/// `condition` with each of its subjects written `_`: the predicate it applies, whatever it applies it to.
fn predicate(condition: &str) -> String {
    let mut out = String::new();
    let mut last = 0;
    for name in subjects(condition) {
        let at = name.as_ptr() as usize - condition.as_ptr() as usize;
        out.push_str(&condition[last..at]);
        out.push('_');
        last = at + name.len();
    }
    out.push_str(&condition[last..]);
    squash(&out)
}

fn squash(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}

/// No value `condition` tested is read in `body` any more, by itself or as a property.
fn gone(condition: &str, body: &str) -> bool {
    let subjects = subjects(condition);
    let read = identifiers(body);
    !subjects.is_empty() && !subjects.iter().any(|s| read.iter().any(|(name, _)| name == s))
}

/// `body` exits early on `condition`: `assert(p(x))` became `if (!p(x)) return`, or on the
/// same predicate applied to a value under another name.
fn guarded(condition: &str, body: &str) -> bool {
    let condition = condition.strip_prefix('!').unwrap_or(condition);
    let subjects = subjects(condition);
    let applied = predicate(condition);
    exits(body).iter().any(|test| {
        let read = identifiers(test);
        let tested = subjects.iter().all(|s| read.iter().any(|(name, _)| name == s));
        let specific = !subjects.is_empty() || applied.contains('(');
        specific && squash(test).contains(&squash(condition))
            || !subjects.is_empty() && tested
            || applied.contains('(') && predicate(test).contains(&applied)
    })
}

/// The tests of the `if (…) return` and `if (…) throw` statements in `body`.
fn exits(body: &str) -> Vec<&str> {
    let mut out = Vec::new();
    for (at, _) in body.match_indices("if") {
        let boundary = |c: char| c.is_alphanumeric() || c == '_' || c == '$' || c == '.';
        let rest = body[at + 2..].trim_start();
        if body[..at].ends_with(boundary) || !rest.starts_with('(') {
            continue;
        }
        let open = body.len() - rest.len();
        let mut depth = 0;
        let Some(close) = body[open..].char_indices().find_map(|(i, c)| {
            depth += match c {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            (depth == 0).then_some(open + i)
        }) else {
            continue;
        };
        let then = body[close + 1..].trim_start().trim_start_matches('{').trim_start();
        if then.starts_with("return") || then.starts_with("throw") {
            out.push(&body[open + 1..close]);
        }
    }
    out
}
