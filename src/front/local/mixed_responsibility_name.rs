use super::{Cx, words};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "mixed-responsibility-name",
    summary: "A function name joining two or more actions with `And`: `loadAndValidate`",
    help: "split it into one function per action, or name the one thing it does",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const VERBS: &[&str] = &[
    "add",
    "apply",
    "assert",
    "attach",
    "build",
    "cache",
    "cancel",
    "check",
    "clean",
    "clear",
    "close",
    "collect",
    "compile",
    "compute",
    "connect",
    "convert",
    "create",
    "decode",
    "delete",
    "deserialize",
    "detach",
    "dispatch",
    "download",
    "emit",
    "encode",
    "ensure",
    "execute",
    "extract",
    "fetch",
    "filter",
    "find",
    "flush",
    "format",
    "generate",
    "get",
    "handle",
    "init",
    "initialize",
    "inject",
    "insert",
    "install",
    "load",
    "log",
    "map",
    "merge",
    "mount",
    "normalize",
    "notify",
    "open",
    "parse",
    "persist",
    "prepare",
    "process",
    "publish",
    "read",
    "register",
    "remove",
    "render",
    "report",
    "reset",
    "resolve",
    "retry",
    "run",
    "save",
    "schedule",
    "send",
    "serialize",
    "set",
    "sort",
    "start",
    "stop",
    "store",
    "subscribe",
    "sync",
    "track",
    "transform",
    "unmount",
    "unsubscribe",
    "update",
    "upload",
    "upsert",
    "validate",
    "verify",
    "wrap",
    "write",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        if !super::is_function(&node.kind()) {
            continue;
        }
        let Some(name) = cx.function_name(node.id()) else { continue };
        let words = words(name);
        let actions: Vec<&str> =
            words.split(|w| w == "and").filter_map(|segment| segment.first().map(String::as_str).filter(|w| VERBS.contains(w))).collect();
        let segments = words.split(|w| w == "and").count();
        let mut distinct = actions.clone();
        distinct.dedup();
        if segments >= 2 && actions.len() == segments && distinct.len() >= 2 {
            let message = format!("`{name}` names {} actions: {}", actions.len(), actions.join(", "));
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}
