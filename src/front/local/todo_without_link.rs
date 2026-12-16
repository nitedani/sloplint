use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "todo-without-link",
    summary: "A `TODO` with no link to the issue that tracks it",
    help: "link the issue, use a `TODO/<label>` your workflow tracks, or do it now",
    profile: None,
    priority: Priority::P4,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (index, (comment, body)) in cx.prose().enumerate() {
        let bare = body.match_indices("TODO").any(|(i, _)| {
            let before = body[..i].chars().next_back();
            let after = body[i + 4..].chars().next();
            let quoted = before == Some('`') && after == Some('`');
            !quoted
                && before.is_none_or(|c| !c.is_alphanumeric() && c != '/' && c != '_')
                && after.is_none_or(|c| !c.is_alphanumeric() && c != '/' && c != '_')
        });
        if bare && !cx.links_nearby(index) {
            out.push(cx.comment_finding(&RULE, comment, "this `TODO` links no issue".to_string()));
        }
    }
}
