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
    /// Per profile: `[app, library]`.
    pub default: [Level; 2],
    /// False for findings about sloplint's own inputs: no directive can hide them.
    pub suppressible: bool,
    /// The default of the rule's configurable limit (`max` in `.sloplint.toml`), if it has one.
    pub max: Option<u32>,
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
    &front::local::ai_prose_comment::RULE,
    &front::local::alibi_comment::RULE,
    &front::local::any_type::RULE,
    &front::local::await_in_loop::RULE,
    &front::local::boolean_positional_args::RULE,
    &front::local::callback_pyramid::RULE,
    &front::local::cognitive_complexity::RULE,
    &front::local::compat_shim::RULE,
    &front::local::double_cast::RULE,
    &front::local::dropped_error_cause::RULE,
    &front::local::duplicate_store_factory::RULE,
    &front::local::effect_fetch_setstate::RULE,
    &front::local::flatmap_filter::RULE,
    &front::local::focused_test::RULE,
    &generated_marker_added::RULE,
    &front::local::history_comment::RULE,
    &front::local::hoist_regex::RULE,
    &front::local::import_alias::RULE,
    &internal_mock::RULE,
    &suppression::INVALID,
    &front::local::leaked_listener::RULE,
    &front::local::long_comment::RULE,
    &front::local::long_condition::RULE,
    &front::local::mixed_positional_options::RULE,
    &front::local::mixed_responsibility_name::RULE,
    &module_cycle::RULE,
    &front::local::monkey_patch::RULE,
    &front::local::narration_comment::RULE,
    &front::local::nested_call_chain::RULE,
    &front::local::nested_ternary::RULE,
    &front::local::non_null_assertion::RULE,
    &front::local::overlapping_cleanup::RULE,
    &front::PARSE_ERROR,
    &front::local::rollback_array::RULE,
    &front::local::self_snapshot::RULE,
    &front::local::sequential_await::RULE,
    &front::local::side_effect_ternary::RULE,
    &front::local::silent_guard::RULE,
    &front::local::swallowed_error::RULE,
    &tangle::RULE,
    &front::local::tautological_assertion::RULE,
    &front::local::tautological_jsdoc::RULE,
    &test_only_export::RULE,
    &front::local::then_truthiness::RULE,
    &front::local::time_in_test::RULE,
    &front::local::todo_without_link::RULE,
    &front::local::too_many_positional::RULE,
    &front::local::ts_ignore::RULE,
    &front::local::type_assertion::RULE,
    &front::local::uncleared_interval::RULE,
    &front::local::unload_listener::RULE,
    &front::local::unreasoned_disable::RULE,
    &front::local::unreleased_reader::RULE,
    &unresolved_import::RULE,
    &front::local::unstable_store_args::RULE,
    &front::local::unused_binding::RULE,
    &unused_export::RULE,
    &unused_file::RULE,
    &suppression::UNUSED,
    &front::local::wall_clock_assertion::RULE,
    &front::local::weak_assertions::RULE,
    &front::local::workaround_without_link::RULE,
    &front::local::wrapper_registry::RULE,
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
