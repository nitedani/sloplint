//! A tsconfig that turns off a strictness flag the base had on: every file it covers loses checks
//! at once, with no line of code to review.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, MODULE_ANCHOR};
use crate::front::local::LineIndex;
use crate::workspace::tsconfig::{self, Options};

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
    "noUncheckedIndexedAccess",
    "exactOptionalPropertyTypes",
    "noImplicitReturns",
    "noFallthroughCasesInSwitch",
    "verbatimModuleSyntax",
    "isolatedModules",
];
/// Flags `strict` turns on unless they are set.
const STRICT_FAMILY: &[&str] = &[
    "strictNullChecks",
    "noImplicitAny",
    "noImplicitThis",
    "strictFunctionTypes",
    "strictBindCallApply",
    "strictPropertyInitialization",
    "alwaysStrict",
    "useUnknownInCatchVariables",
    "strictBuiltinIteratorReturn",
];

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let head = places.after();
    for (path, new) in &head.snapshot.configs.options {
        if !tsconfig::is_root(path) {
            continue;
        }
        let Some(old) = places.before().snapshot.configs.options.get(path) else { continue };
        let Some(source) = head.snapshot.real_path(path) else { continue };
        let Some(text) = head.snapshot.text(&source) else { continue };
        for flag in FLAGS.iter().chain(STRICT_FAMILY) {
            // Losing strict also loses its implied flags. Report the cause once.
            let implied = STRICT_FAMILY.contains(flag) && old.get(flag).is_null() && new.get(flag).is_null();
            if implied || effective(old, flag) != Some(true) || effective(new, flag) != Some(false) {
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

fn effective(options: &Options, flag: &str) -> Option<bool> {
    if let Some(value) = options.get(flag).as_bool() {
        return Some(value);
    }
    if options.incomplete {
        return None;
    }
    Some(STRICT_FAMILY.contains(&flag) && options.get("strict").as_bool() == Some(true))
}
