use super::{Category, Priority, Rule, Run};
use crate::finding::{Finding, Level};
use crate::model::{FileKind, Program};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "unit-spec-policy",
    summary: "The change adds a test file or a test block with no `Unit-spec: <path>` trailer on a commit (`[policy] unit_specs = \"restricted\"`)",
    help: "cover the behavior in an end-to-end test, or name the spec in a `Unit-spec: <path> — <why>` commit trailer",
    default: [Level::Off; 2],
    priority: Priority::P3,
    category: Category::Policy,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

fn run(head: &Program, base: &Program, out: &mut Vec<Finding>) {
    let named: Vec<&str> = head.snapshot.history.iter().filter(|c| c.branch).flat_map(|c| &c.unit_specs).map(String::as_str).collect();
    for facts in head.files.iter().filter(|f| f.kind == FileKind::Test) {
        if named.iter().any(|path| facts.path.as_str() == *path || facts.path.is_under(path.trim_end_matches('/'))) {
            continue;
        }
        let Some(base_file) = base.file(&facts.path) else {
            out.push(Finding::at_file(&RULE, &facts.path, "this change adds a test file".to_string()));
            continue;
        };
        let mut at_base: BTreeMap<&str, usize> = BTreeMap::new();
        for title in base.files[base_file].functions.iter().filter_map(|f| f.test.as_deref()) {
            *at_base.entry(title).or_default() += 1;
        }
        for function in &facts.functions {
            let Some(title) = function.test.as_deref() else { continue };
            match at_base.get_mut(title) {
                Some(count) if *count > 0 => *count -= 1,
                _ => {
                    let message = format!("this change adds the test {title}");
                    out.push(Finding::new(&RULE, &facts.path, function.span, &function.anchor, title, message));
                }
            }
        }
    }
}
