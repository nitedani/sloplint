//! A tsconfig that turns off a strictness flag the base had on: every file it covers loses checks
//! at once, with no line of code to review.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, MODULE_ANCHOR};
use crate::front::local::LineIndex;
use crate::model::{Program, RepoPath};
use crate::workspace;
use serde_json::Value;

pub static RULE: Rule = Rule {
    id: "strictness-regression",
    summary: "A `tsconfig` that turns off a strictness flag the base had on: `strict`, `strictNullChecks`, `noImplicitAny`, `noUncheckedIndexedAccess` and the like",
    help: "keep the flag on and fix what it reports",
    profile: None,
    priority: Priority::P1,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: false,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

const FLAGS: &[&str] = &[
    "strict",
    "strictNullChecks",
    "noImplicitAny",
    "noUncheckedIndexedAccess",
    "exactOptionalPropertyTypes",
    "noImplicitReturns",
    "noFallthroughCasesInSwitch",
    "verbatimModuleSyntax",
    "isolatedModules",
];
/// Flags `strict` turns on unless they are set.
const STRICT_FAMILY: &[&str] = &["strictNullChecks", "noImplicitAny"];
const MAX_EXTENDS: usize = 8;

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    for (path, text) in head.snapshot.texts() {
        let name = path.file_name();
        if !name.starts_with("tsconfig") || !name.ends_with(".json") || base.snapshot.text(path).is_none() {
            continue;
        }
        for flag in FLAGS {
            // A flag `strict` implies counts only where it was set itself: turning `strict` off is one finding.
            let implied = STRICT_FAMILY.contains(flag) && explicit(base, path, flag).is_none();
            if implied || effective(base, path, flag) != Some(true) || effective(head, path, flag) == Some(true) {
                continue;
            }
            let message = format!("`{flag}` was on at base and is off now");
            let mut finding = Finding::new(&RULE, path, Default::default(), MODULE_ANCHOR, flag, message);
            let at = text.find(&format!("\"{flag}\"")).unwrap_or(0) as u32;
            finding.span = LineIndex::new(text).span(at, at);
            out.push(finding);
        }
    }
}

/// A flag's value in a tsconfig, through `extends` within the repository and `strict`.
fn effective(program: &Program, path: &RepoPath, flag: &str) -> Option<bool> {
    explicit(program, path, flag).or_else(|| STRICT_FAMILY.contains(&flag).then(|| explicit(program, path, "strict")).flatten())
}

/// A flag's value as a tsconfig or one it extends sets it.
fn explicit(program: &Program, path: &RepoPath, flag: &str) -> Option<bool> {
    chain(program, path).iter().find_map(|options| options.get(flag).and_then(Value::as_bool))
}

/// The `compilerOptions` of a tsconfig and of each one it extends, nearest first.
fn chain(program: &Program, path: &RepoPath) -> Vec<serde_json::Map<String, Value>> {
    let mut out = Vec::new();
    let mut next = vec![path.clone()];
    while let Some(path) = next.pop() {
        if out.len() >= MAX_EXTENDS {
            break;
        }
        let Some(config) = program.snapshot.text(&path).and_then(|t| workspace::parse_jsonc(t).ok()) else { continue };
        out.push(config.get("compilerOptions").and_then(Value::as_object).cloned().unwrap_or_default());
        let parents: Vec<&str> = match config.get("extends") {
            Some(Value::String(s)) => vec![s.as_str()],
            Some(Value::Array(a)) => a.iter().filter_map(Value::as_str).collect(),
            _ => Vec::new(),
        };
        // A later entry of an `extends` array overrides an earlier one.
        for parent in parents.into_iter().filter(|p| p.starts_with('.')) {
            let target = workspace::join(workspace::parent(path.as_str()), parent);
            let target = target.map(|t| if t.ends_with(".json") { t } else { format!("{t}.json") });
            next.extend(target.map(RepoPath::new));
        }
    }
    out
}
