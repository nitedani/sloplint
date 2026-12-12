//! A Markdown table whose rows do not line up with its header, which GitHub renders with cells
//! dropped, padded or split.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::markdown::{self, Kind, Markdown};

pub static RULE: Rule = Rule {
    id: "broken-markdown-table",
    summary: "A Markdown table row with more or fewer cells than its header, or a `|` inside a code span that splits a cell",
    help: "escape every `|` inside a cell as `\\|`, in code spans too, and give each row the header's cells",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Markdown(check),
    rewitness: None,
};

fn check(doc: &Markdown, out: &mut Vec<Finding>) {
    let mut columns = None;
    for (i, line) in doc.lines.iter().enumerate() {
        if line.kind != Kind::Table {
            columns = None;
            continue;
        }
        let cells = markdown::cells(line.text);
        let header = *columns.get_or_insert(cells.len());
        let message = if cells.iter().any(|c| markdown::has_unclosed_code_span(c)) {
            "a `|` inside a code span ends this cell; escape it as `\\|`".to_string()
        } else if cells.len() != header {
            format!("this row has {} cell(s) and the header {header}, so GitHub drops or pads cells", cells.len())
        } else {
            continue;
        };
        out.push(doc.finding(&RULE, i, 0, line.text.len(), line.text.trim(), message));
    }
}
