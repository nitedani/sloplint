use super::{Cx, has_phrase};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "workaround-without-link",
    summary: "A workaround, hack or `FIXME` comment with no link to the upstream issue anywhere in its comment block",
    help: "fix the root cause, or link the upstream issue: `TODO: remove once <link> is released`",
    profile: None,
    priority: Priority::P3,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const WORDS: &[&str] = &[
    "workaround",
    "workarounds",
    "work around",
    "work-around",
    "hack",
    "hacks",
    "hacky",
    "bandaid",
    "band-aid",
    "kludge",
    "temporary fix",
];
const MARKERS: &[&str] = &["FIXME", "XXX"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (index, (comment, body)) in cx.prose().enumerate() {
        let lower = body.to_lowercase();
        let found = WORDS.iter().find(|w| has_phrase(&lower, w)).or_else(|| MARKERS.iter().find(|m| has_phrase(&body, m)));
        if let Some(found) = found
            && !cx.links_nearby(index)
        {
            let message = format!("this `{found}` comment links no upstream issue");
            out.push(cx.comment_finding(&RULE, comment, message));
        }
    }
}
