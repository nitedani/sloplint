//! Engine 4, regex automata: patterns that cannot work as written, and regex state shared between
//! calls. Each rule reads the regexes the front end's walk finds in a file and what the automaton
//! library proves about them.

use crate::finding::Finding;
use crate::flow::regex::lost_escapes;
use crate::front::local::Cx;
use crate::front::local::catastrophic_regex::{Held, sites};
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static BROKEN_REGEX: Rule = Rule {
    id: "broken-regex",
    summary: "A regex that cannot work as written: an empty class `[]`, a backreference to a group that cannot have matched, a surrogate pair split without the `u` flag, or `new RegExp('\\d')` whose escape the string ate",
    help: "fix the pattern: add the `u` flag, double the backslash in the string, or remove the dead part",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(broken),
    rewitness: None,
};

pub static STATEFUL_REGEX_LASTINDEX: Rule = Rule {
    id: "stateful-regex-lastindex",
    summary: "A `g` or `y` regex kept in a module or a field and used with `test` or `exec` without resetting `lastIndex`: each call starts where the last one stopped",
    help: "create the regex where it is used, drop the `g` flag, or reset `lastIndex = 0`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(stateful),
    rewitness: None,
};

pub static NON_GLOBAL_REGEX_IN_ALL_METHOD: Rule = Rule {
    id: "non-global-regex-in-all-method",
    summary: "`s.matchAll(/x/)` or `s.replaceAll(/x/, y)` with a regex without the `g` flag: it throws a `TypeError`",
    help: "add the `g` flag",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(non_global),
    rewitness: None,
};

fn broken(cx: &Cx, out: &mut Vec<Finding>) {
    for site in sites(cx) {
        let mut problems: Vec<String> = site
            .pieces
            .iter()
            .flat_map(|piece| lost_escapes(piece))
            .map(|escape| {
                let read = if escape == "\\b" { "a backspace".to_string() } else { format!("`{}`", &escape[1..]) };
                format!("in a string `{escape}` is {read}, so `RegExp` never sees `{escape}`; write `\\{escape}` or use a regex literal")
            })
            .collect();
        if let Some(regex) = site.regex() {
            problems.extend(regex.defects().iter().map(ToString::to_string));
        }
        if !problems.is_empty() {
            out.push(cx.finding(&BROKEN_REGEX, site.node, problems.join("; ")));
        }
    }
}

fn stateful(cx: &Cx, out: &mut Vec<Finding>) {
    for site in sites(cx) {
        let Some(flag) = site.flags.as_deref().and_then(|f| f.chars().find(|c| matches!(c, 'g' | 'y'))) else { continue };
        let empty = site.regex().is_some_and(|r| r.matches_empty());
        let shared = matches!(site.held, Held::Module | Held::Field);
        for found in site.uses.iter().filter(|u| matches!(u.method, "test" | "exec")) {
            let message = if found.drives_loop && empty {
                format!(
                    "this loop never ends once `{}` matches the empty string: `{}` leaves `lastIndex` where it was",
                    site.shown(),
                    found.method
                )
            } else if shared && found.in_function && !found.reset && (found.method == "test" || !found.looped) {
                format!(
                    "`{}` is shared between calls and its `{flag}` flag makes `{}` start at the previous call's `lastIndex`: the next call on a matching string can fail",
                    site.shown(),
                    found.method
                )
            } else {
                continue;
            };
            out.push(cx.finding(&STATEFUL_REGEX_LASTINDEX, found.node, message));
        }
    }
}

fn non_global(cx: &Cx, out: &mut Vec<Finding>) {
    for site in sites(cx) {
        if site.flags.as_deref().is_none_or(|f| f.contains('g')) {
            continue;
        }
        for found in site.uses.iter().filter(|u| matches!(u.method, "matchAll" | "replaceAll")) {
            let message = format!("`{}` with `{}`, which has no `g` flag, throws a `TypeError`", found.method, site.shown());
            out.push(cx.finding(&NON_GLOBAL_REGEX_IN_ALL_METHOD, found.node, message));
        }
    }
}
