//! The one list of what sloplint checks. `--list-rules`, every rule-id validation, SARIF and severities read it.

mod generated_marker_added;
mod internal_mock;
mod module_cycle;
pub mod suppression;
mod tangle;
mod test_only_export;
mod unresolved_import;
mod unused_export;
mod unused_file;

use crate::finding::{Finding, Level};
use crate::front;
use crate::model::Program;

pub struct Rule {
    /// Kebab-case, names the defect.
    pub id: &'static str,
    pub summary: &'static str,
    pub help: &'static str,
    pub default: Level,
    /// False for findings about sloplint's own inputs: no directive can hide them.
    pub suppressible: bool,
    pub run: Run,
    /// In diff mode, replaces the witness of a new or worsened finding with evidence from the base.
    pub rewitness: Option<fn(head: &Program, base: &Program, &mut Finding)>,
}

pub enum Run {
    /// Pattern-matches one file's syntax inside `front`.
    Local(front::LocalCheck),
    /// Reads the linked program of one snapshot.
    Program(fn(&Program, &mut Vec<Finding>)),
    /// Compares the head program with the base; runs in diff mode only.
    Delta(fn(&Program, &Program, &mut Vec<Finding>)),
    /// Emitted by the pipeline itself.
    Core,
}

/// Sorted by id.
pub static RULES: &[&Rule] = &[
    &generated_marker_added::RULE,
    &internal_mock::RULE,
    &suppression::INVALID,
    &module_cycle::RULE,
    &front::PARSE_ERROR,
    &front::local::side_effect_ternary::RULE,
    &front::local::swallowed_error::RULE,
    &tangle::RULE,
    &test_only_export::RULE,
    &front::local::then_truthiness::RULE,
    &unresolved_import::RULE,
    &front::local::unused_binding::RULE,
    &unused_export::RULE,
    &unused_file::RULE,
    &suppression::UNUSED,
];

#[cfg(test)]
mod tests {
    use super::RULES;

    #[test]
    fn ids_are_sorted_unique_kebab_case() {
        for pair in RULES.windows(2) {
            assert!(pair[0].id < pair[1].id, "{} must sort before {}", pair[0].id, pair[1].id);
        }
        for rule in RULES {
            assert!(
                rule.id.split('-').all(|w| !w.is_empty() && w.bytes().all(|b| b.is_ascii_lowercase())),
                "{} is not kebab-case",
                rule.id
            );
            assert!(!rule.summary.is_empty() && !rule.help.is_empty(), "{} needs a summary and help", rule.id);
        }
    }
}
