//! An exported signature whose concrete type became `any`, `unknown`, `Function` or `object`.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::{self, Correspondence};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "type-widening-regression",
    summary: "An exported function parameter or return type that was concrete at base and is `any`, `unknown`, `Function`, `object` or `Record<string, any>` now",
    help: "keep the concrete type, or narrow the new one to what the function handles",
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

const WIDE: &[&str] = &["any", "unknown", "Function", "object", "{}", "Object", "Record<string,any>", "Record<string,unknown>"];

fn widened(old: Option<&String>, new: Option<&String>) -> bool {
    old.is_some_and(|o| !WIDE.contains(&o.as_str())) && new.is_some_and(|n| WIDE.contains(&n.as_str()))
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    for super::Continued { path, function, base_path, before, .. } in super::same_functions(places) {
        if function.exported_as.is_empty() || before.exported_as.is_empty() {
            continue;
        }
        let mut widen = |what: String, old: Option<&String>, new: Option<&String>| {
            if widened(old, new) {
                let message =
                    format!("{what} of `{}` widened from `{}` to `{}`", function.label(), old.map_or("", |s| s), new.map_or("", |s| s));
                let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, &what, message);
                finding.witness.push(Witness { path: base_path.clone(), span: before.span, note: "the concrete type at base".to_string() });
                out.push(finding);
            }
        };
        for (old, param) in correspondence::params(before, function) {
            widen(format!("`{}`", param.name.as_deref().unwrap_or("a parameter")), old.type_text.as_ref(), param.type_text.as_ref());
        }
        widen("the return type".to_string(), before.returns.as_ref(), function.returns.as_ref());
    }
}
