//! An exported default that changed value: every caller that leaves the parameter out now gets
//! different behavior, with no call site in the diff.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::{self, Correspondence};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "default-changed",
    summary: "An exported function whose default parameter value changed from one literal to another",
    help: "keep the default and pass the new value where it is needed, or call the change out to every caller",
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

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    for super::Continued { path, function, base_path, before, .. } in super::same_functions(places) {
        if function.exported_as.is_empty() || before.exported_as.is_empty() {
            continue;
        }
        for (old, param) in correspondence::params(before, function) {
            let (Some(new), Some(was)) = (&param.default, &old.default) else { continue };
            if new != was {
                let name = param.name.as_deref().unwrap_or("a parameter");
                let message = format!("the default of `{name}` in `{}` changed from `{was}` to `{new}`", function.label());
                let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, name, message);
                finding.witness.push(Witness { path: base_path.clone(), span: before.span, note: format!("`{was}` at base") });
                out.push(finding);
            }
        }
    }
}
