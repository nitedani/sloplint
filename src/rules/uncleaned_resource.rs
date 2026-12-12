use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, Program};

pub static RULE: Rule = Rule {
    id: "uncleaned-resource",
    summary: "A React effect that starts an interval, subscription, listener, observer or connection that its cleanup does not release",
    help: "return a cleanup that clears, unsubscribes, removes or closes what the effect started",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &["leaked-listener", "uncleared-interval"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for file in program.files.iter().filter(|file| file.kind == FileKind::Source) {
        for component in &file.components {
            let function = &file.functions[component.function];
            for effect in &component.effects {
                for acquire in effect.acquires.iter().filter(|a| !a.released) {
                    let subject = acquire.target.as_ref().map_or_else(|| acquire.kind.clone(), |t| format!("{} on {t}", acquire.kind));
                    let mut finding = Finding::new(
                        &RULE,
                        &file.path,
                        effect.span,
                        &function.anchor,
                        &subject,
                        format!("`{}` starts a resource this effect leaves active", acquire.kind),
                    );
                    finding.witness.push(Witness { path: file.path.clone(), span: acquire.span, note: format!("acquisition: {subject}") });
                    let note =
                        if effect.cleanup { "the returned cleanup leaves this resource active" } else { "the effect returns no cleanup" };
                    finding.witness.push(Witness { path: file.path.clone(), span: effect.span, note: note.to_owned() });
                    out.push(finding);
                }
            }
        }
    }
}
