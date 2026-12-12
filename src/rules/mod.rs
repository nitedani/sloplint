//! The one list of what zeroslop checks. `--list-rules`, every rule-id validation, SARIF and severities read it.

mod complexity_regression;
mod deleted_assertion;
mod duplicate_code;
mod duplicate_type_shape;
mod field_leak;
mod forwarding_chain;
mod generated_marker_added;
mod internal_mock;
pub mod lexicon;
mod module_cycle;
mod mutating_query;
mod near_duplicate;
mod patch_pileup;
mod pr_oversized;
mod pure_forwarder;
mod sibling_naming;
mod single_implementation_interface;
mod stacked_retry;
pub mod suppression;
mod suppression_added;
mod surface_growth;
mod tangle;
mod test_app_source_import;
mod test_only_export;
mod test_without_assertion;
mod unit_spec_policy;
mod unresolved_import;
mod unused_export;
mod unused_file;

use crate::finding::{Finding, Level, Witness};
use crate::front;
use crate::model::{FunctionId, Program};

pub struct Rule {
    /// Kebab-case, names the defect.
    pub id: &'static str,
    pub summary: &'static str,
    pub help: &'static str,
    /// Per profile: `[app, library]`.
    pub default: [Level; 2],
    /// False for findings about zeroslop's own inputs: no directive can hide them.
    pub suppressible: bool,
    /// The default of the rule's configurable limit (`max` in `.zeroslop.toml`), if it has one.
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
    /// Reads the linked program and what the `Local` and `Program` rules found in it, before
    /// suppressions.
    Findings(fn(&Program, &[Finding], &mut Vec<Finding>)),
    /// Compares the head program with the base; runs in diff mode only.
    Delta(fn(&Program, &Program, &mut Vec<Finding>)),
    /// A rule of the TypeScript type checker inside `front`, by its tsrs name.
    TypeAware(&'static str),
    /// Emitted by the pipeline itself.
    Core,
}

/// Sorted by id.
pub static RULES: &[&Rule] = &[
    &front::local::ai_prose_comment::RULE,
    &front::local::alibi_comment::RULE,
    &front::local::any_type::RULE,
    &front::local::await_in_loop::RULE,
    &front::typecheck::AWAIT_NON_PROMISE,
    &front::local::boolean_naming::RULE,
    &front::local::boolean_positional_args::RULE,
    &front::local::callback_pyramid::RULE,
    &front::local::cognitive_complexity::RULE,
    &front::local::compat_shim::RULE,
    &complexity_regression::RULE,
    &front::local::console_log::RULE,
    &deleted_assertion::RULE,
    &front::local::double_cast::RULE,
    &front::local::dropped_error_cause::RULE,
    &duplicate_code::RULE,
    &front::local::duplicate_store_factory::RULE,
    &front::typecheck::DUPLICATE_TYPE_CONSTITUENT,
    &duplicate_type_shape::RULE,
    &front::local::effect_fetch_setstate::RULE,
    &front::local::empty_string_sentinel::RULE,
    &front::typecheck::EXHAUSTIVE_UNION,
    &field_leak::RULE,
    &front::local::flatmap_filter::RULE,
    &front::typecheck::FLOATING_PROMISE,
    &front::local::focused_test::RULE,
    &front::typecheck::FOR_IN_ARRAY,
    &forwarding_chain::RULE,
    &generated_marker_added::RULE,
    &front::local::history_comment::RULE,
    &front::local::hoist_regex::RULE,
    &front::local::hot_path_allocation::RULE,
    &front::typecheck::IMPLIED_EVAL,
    &front::local::import_alias::RULE,
    &front::local::in_narrowing::RULE,
    &internal_mock::RULE,
    &suppression::INVALID,
    &front::local::leaked_listener::RULE,
    &front::local::long_comment::RULE,
    &front::local::long_condition::RULE,
    &front::typecheck::MISUSED_PROMISE,
    &front::local::mixed_positional_options::RULE,
    &front::local::mixed_responsibility_name::RULE,
    &module_cycle::RULE,
    &front::local::module_state::RULE,
    &front::local::monkey_patch::RULE,
    &mutating_query::RULE,
    &front::local::narration_comment::RULE,
    &near_duplicate::RULE,
    &front::local::nested_call_chain::RULE,
    &front::local::nested_ternary::RULE,
    &front::local::non_null_assertion::RULE,
    &front::typecheck::OBJECT_TO_STRING,
    &front::local::overlapping_cleanup::RULE,
    &front::local::param_mutation::RULE,
    &front::PARSE_ERROR,
    &patch_pileup::RULE,
    &front::local::plain_error_throw::RULE,
    &pr_oversized::RULE,
    &front::local::private_hash::RULE,
    &pure_forwarder::RULE,
    &front::local::raw_sql::RULE,
    &front::typecheck::REDUNDANT_TYPE_CONSTITUENT,
    &front::local::reexport_only_module::RULE,
    &front::local::repeated_literal::RULE,
    &front::local::rollback_array::RULE,
    &front::local::self_snapshot::RULE,
    &front::local::sequential_await::RULE,
    &sibling_naming::RULE,
    &front::local::side_effect_ternary::RULE,
    &front::local::silent_guard::RULE,
    &single_implementation_interface::RULE,
    &stacked_retry::RULE,
    &suppression_added::RULE,
    &surface_growth::RULE,
    &front::local::swallowed_error::RULE,
    &front::local::tailwind_arbitrary_px::RULE,
    &tangle::RULE,
    &front::local::tautological_assertion::RULE,
    &front::local::tautological_jsdoc::RULE,
    &test_app_source_import::RULE,
    &test_only_export::RULE,
    &test_without_assertion::RULE,
    &front::local::then_chain::RULE,
    &front::local::then_truthiness::RULE,
    &front::typecheck::THROW_NON_ERROR,
    &front::local::time_in_test::RULE,
    &front::local::todo_without_link::RULE,
    &front::local::too_many_positional::RULE,
    &front::local::trivial_test::RULE,
    &front::local::ts_ignore::RULE,
    &front::local::type_assertion::RULE,
    &front::typecheck::UNBOUND_METHOD,
    &front::local::uncleared_interval::RULE,
    &unit_spec_policy::RULE,
    &front::local::unload_listener::RULE,
    &front::typecheck::UNNECESSARY_CONDITION,
    &front::typecheck::UNNECESSARY_TYPE_ASSERTION,
    &front::local::unreasoned_disable::RULE,
    &front::local::unreleased_reader::RULE,
    &unresolved_import::RULE,
    &front::typecheck::UNSORTED_ARRAY_SORT,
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

/// A finding about function `id`, keyed by its normalized body.
fn at_function(rule: &'static Rule, program: &Program, id: FunctionId, message: String) -> Finding {
    let function = program.function(id);
    let mut finding = Finding::new(rule, program.function_path(id), function.span, &function.anchor, "", message);
    finding.content = function.content;
    finding
}

fn function_witness(program: &Program, id: FunctionId, note: String) -> Witness {
    Witness { path: program.function_path(id).clone(), span: program.function(id).span, note }
}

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

    #[test]
    fn readme_rule_table_matches_registry() {
        let mut listed = std::collections::BTreeMap::new();
        for line in include_str!("../../README.md").lines() {
            let mut cells = line.split('|').map(str::trim).skip(1);
            let (Some(id), Some(level)) = (cells.next(), cells.next()) else { continue };
            let Some(id) = id.strip_prefix('`').and_then(|id| id.strip_suffix('`')) else { continue };
            assert!(listed.insert(id, level).is_none(), "README.md lists `{id}` twice");
        }
        for rule in RULES {
            let [app, library] = rule.default;
            let level = if app == library { app.as_str().to_string() } else { format!("{} / {}", app.as_str(), library.as_str()) };
            assert_eq!(listed.remove(rule.id), Some(level.as_str()), "README.md must list `{}` as {level}", rule.id);
        }
        assert!(listed.is_empty(), "README.md lists rules that do not exist: {listed:?}");
    }
}
