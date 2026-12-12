use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "persisted-rmw-across-await",
    summary: "A function that reads persisted state (a file, storage, a store), awaits other work, then writes back a value built from what it read, so concurrent calls lose each other's writes",
    help: "read and write under one lock or transaction, or write with an updater that reads the current value",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Shape,
    shadows: &[],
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
            for (index, write) in trace.events.iter().enumerate().filter(|(_, e)| e.kind == AsyncEventKind::Write && !e.uses.is_empty()) {
                let Some(stem) = write.store_stem() else { continue };
                let preceding = &trace.events[..index];
                let receiver = write.receiver_text(text);
                let Some(read_at) = preceding.iter().rposition(|read| {
                    read.kind == AsyncEventKind::Read
                        && read.store_stem() == Some(stem)
                        && read.key == write.key
                        && read.receiver == write.receiver
                        && read.receiver_text(text) == receiver
                        && read.binds.as_ref().is_some_and(|binding| write.uses.contains(binding))
                }) else {
                    continue;
                };
                let read = &preceding[read_at];
                let awaits: Vec<_> =
                    preceding[read_at + 1..].iter().filter(|awaited| awaited.suspends_after(read) && !awaited.callee.is_empty()).collect();
                if awaits.is_empty() {
                    continue;
                }
                let message = format!("`{}` writes state from `{}` after awaiting {} other calls", write.callee, read.callee, awaits.len());
                let subject = format!("{}:{}:{}", read.callee, write.callee, write.key.as_deref().unwrap_or_default());
                let mut finding = Finding::new(&RULE, &file.path, write.span, &function.anchor, &subject, message);
                finding.measure = awaits.len() as u32;
                finding.witness.push(Witness { path: file.path.clone(), span: read.span, note: format!("reads with `{}`", read.callee) });
                for awaited in awaits.into_iter().take(3) {
                    finding.witness.push(Witness {
                        path: file.path.clone(),
                        span: awaited.span,
                        note: format!("awaits `{}`", awaited.callee),
                    });
                }
                finding.witness.push(Witness {
                    path: file.path.clone(),
                    span: write.span,
                    note: format!("writes with `{}`", write.callee),
                });
                out.push(finding);
            }
        }
    }
}
