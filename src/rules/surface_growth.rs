//! A change that widens a module's surface at once: an exported options type that gains four
//! members, or a file that gains eight exports. Each one is API someone must learn and keep.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::Finding;
use crate::model::FileKind;

pub static RULE: Rule = Rule {
    id: "surface-growth",
    summary: "An exported interface or object type that gains four or more members, or a file that gains eight or more exports, in one change",
    help: "add only the members and exports a caller needs today, or split the change",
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

const MIN_MEMBERS: usize = 4;
const MIN_EXPORTS: usize = 8;

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    for facts in head.files.iter().filter(|f| f.kind == FileKind::Source) {
        let Some(before) = base.file(&facts.path).map(|f| &base.files[f]) else { continue };
        for declared in facts.types.iter().filter(|t| !t.exported_as.is_empty()) {
            let Some(old) = before.types.iter().find(|t| t.name == declared.name && !t.exported_as.is_empty()) else { continue };
            let added: Vec<&str> = declared.members.iter().filter(|m| !old.members.contains(m)).map(String::as_str).collect();
            if added.len() >= MIN_MEMBERS {
                let message = format!("`{}` gains {} members in this change: {}", declared.name, added.len(), added.join(", "));
                let mut finding = Finding::new(&RULE, &facts.path, declared.span, &declared.anchor, &added.join(","), message);
                finding.measure = added.len() as u32;
                out.push(finding);
            }
        }
        let added: Vec<&str> =
            facts.exports.iter().map(|e| e.name.as_str()).filter(|name| !before.exports.iter().any(|e| e.name == *name)).collect();
        if added.len() >= MIN_EXPORTS {
            let message = format!("this file gains {} exports in this change: {}", added.len(), added.join(", "));
            let mut finding = Finding::at_file(&RULE, &facts.path, message);
            finding.measure = added.len() as u32;
            out.push(finding);
        }
    }
}
