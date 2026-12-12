use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "toctou-across-await",
    summary: "A check of a shared map or a path, an `await`, then an act on the same key or path: two callers can both pass the check",
    help: "store the promise itself in the map, or check and act in one atomic call",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &["stale-check-after-await"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    use crate::model::{AsyncEventKind, FileKind};

    for file in program.files.iter().filter(|f| f.kind == FileKind::Source) {
        let text = program.snapshot.text(&file.path).map_or("", AsRef::as_ref);
        for trace in file.async_traces.iter().filter(|t| !t.inside_lock) {
            let function = &file.functions[trace.function];
            for (index, write) in trace.events.iter().enumerate().filter(|(_, e)| e.kind == AsyncEventKind::Write && e.key.is_some()) {
                let path_action = write.is_path_action();
                if !path_action && !matches!(write.callee.as_str(), "set" | "add") {
                    continue;
                }
                let preceding = &trace.events[..index];
                let receiver = write.receiver_text(text);
                let Some(check_at) = preceding.iter().rposition(|check| {
                    (check.kind == AsyncEventKind::Check || check.kind == AsyncEventKind::Read && check.callee == "has")
                        && check.key == write.key
                        && check.is_path_check() == path_action
                        && (path_action || check.receiver == write.receiver && check.receiver_text(text) == receiver)
                }) else {
                    continue;
                };
                let check = &preceding[check_at];
                if check.kind != AsyncEventKind::Check {
                    continue;
                }
                let Some(awaited) = preceding[check_at + 1..].iter().find(|e| e.suspends_after(check)) else {
                    continue;
                };
                let subject = format!("{}:{}:{}", check.callee, write.callee, write.key.as_deref().unwrap_or_default());
                let message = format!("`{}` checks shared state that `{}` acts on after an await", check.callee, write.callee);
                let mut finding = Finding::new(&RULE, &file.path, function.span, &function.anchor, &subject, message);
                finding.witness = [
                    (check, format!("checks with `{}`", check.callee)),
                    (awaited, "suspends here".to_string()),
                    (write, format!("acts with `{}`", write.callee)),
                ]
                .into_iter()
                .map(|(e, note)| Witness { path: file.path.clone(), span: e.span, note })
                .collect();
                out.push(finding);
            }
        }
    }
}
