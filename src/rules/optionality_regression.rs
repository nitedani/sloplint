//! An exported parameter or property that callers could leave out at base and must pass now.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "optionality-regression",
    summary: "An exported function parameter, or a property of an exported type, that was optional at base and is required now: every caller that left it out breaks",
    help: "keep it optional with a default, or update every caller in the same change",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};
use crate::model::Program;

fn run(head: &Program, base: &Program, out: &mut Vec<Finding>) {
    for (path, function, before) in super::same_functions(head, base) {
        if function.exported_as.is_empty() || before.exported_as.is_empty() {
            continue;
        }
        for (param, old) in function.params.iter().zip(&before.params) {
            if old.optional && !param.optional && param.name == old.name {
                let name = param.name.as_deref().unwrap_or("a parameter");
                let message = format!("`{name}` of `{}` was optional and is required now", function.label());
                let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, name, message);
                finding.witness.push(Witness { path: path.clone(), span: before.span, note: "optional at base".to_string() });
                out.push(finding);
            }
        }
    }
    for facts in &head.files {
        let Some(old_file) = base.file(&facts.path).map(|f| &base.files[f]) else { continue };
        for declared in facts.types.iter().filter(|t| !t.exported_as.is_empty()) {
            let Some(old) = old_file.types.iter().find(|t| t.name == declared.name && !t.exported_as.is_empty()) else { continue };
            for field in &declared.fields {
                if !field.optional && old.fields.iter().any(|f| f.name == field.name && f.optional) {
                    let message = format!("`{}.{}` was optional and is required now", declared.name, field.name);
                    let mut finding = Finding::new(&RULE, &facts.path, declared.span, &declared.anchor, &field.name, message);
                    finding.witness.push(Witness { path: facts.path.clone(), span: old.span, note: "optional at base".to_string() });
                    out.push(finding);
                }
            }
        }
    }
}
