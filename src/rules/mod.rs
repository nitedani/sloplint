//! The one list of what slopzero checks. `--list-rules`, every rule-id validation, SARIF and severities read it.

mod ai_markdown_slop;
mod asymmetric_clone_edit;
mod barrel_bloat;
mod bolted_on_parameter;
mod branch_accretion;
mod broken_markdown_table;
mod call_site_ritual;
mod cast_and_probe;
mod complexity_regression;
#[allow(dead_code, reason = "W11 swaps these in for the local rules")]
mod constant_parameter;
mod data_clump;
mod dead_default;
mod default_changed;
mod deleted_assertion;
mod deleted_invariant;
mod deleted_test;
mod deps_bag;
mod deps_suppression_density;
mod dto_strip;
mod duplicate_code;
mod duplicate_type_shape;
mod duplicate_union;
mod effect_cascade;
mod field_leak;
mod forwarding_chain;
mod function_churn_thrash;
mod generated_marker_added;
mod generic_imports_specific;
mod god_module;
mod hotspot_function;
mod hub_module;
mod inlined_slice_complexity;
mod interface_churn;
mod internal_mock;
mod layer_inversion;
mod leaky_seam;
pub mod lexicon;
mod misplaced_export;
mod missing_abort_propagation;
mod module_cycle;
mod moved_and_modified;
mod mutating_query;
mod near_duplicate;
mod near_duplicate_type;
mod optional_spread_ritual;
mod optionality_regression;
mod package_cycle;
mod patch_pileup;
mod persisted_rmw_across_await;
mod phantom_option_member;
mod pr_oversized;
mod prop_drilling;
mod pure_forwarder;
mod repeated_dispatch;
mod reset_effect;
mod scattered_env_read;
mod shotgun_surgery;
mod sibling_adapter_clone;
mod sibling_naming;
mod single_implementation_interface;
mod softened_failure;
#[allow(dead_code, reason = "W11 swaps these in for the local rules")]
mod speculative_option;
mod stacked_retry;
mod stale_comment_reference;
mod state_accretion;
mod state_explosion;
mod strictness_regression;
pub mod suppression;
mod suppression_added;
mod suppression_cluster;
mod surface_growth;
mod swapped_arguments;
mod sync_to_async;
mod tangle;
mod temporal_coupling;
mod test_app_source_import;
mod test_double_in_prod_type;
mod test_only_export;
mod test_without_assertion;
mod toctou_across_await;
mod type_widening_regression;
mod uncleaned_resource;
mod unit_mismatch;
mod unnecessary_export_hop;
mod unpassed_prop;
mod unresolved_import;
mod unused_export;
mod unused_file;
mod unused_result;
mod write_only_field;

use crate::finding::{Finding, Witness};
use crate::front;
use crate::markdown;
use crate::model::{FileKind, Function, FunctionId, Profile, Program, RepoPath};
use serde::Deserialize;
use std::collections::BTreeMap;

pub struct Rule {
    /// Kebab-case, names the defect.
    pub id: &'static str,
    pub summary: &'static str,
    pub help: &'static str,
    /// The only packages the rule checks by default, or every package when `None`.
    pub profile: Option<Profile>,
    /// How much a true finding matters: orders the output and, against `--fail-on`, sets the exit code.
    pub priority: Priority,
    pub category: Category,
    pub lane: Lane,
    /// Rules whose finding this rule's finding replaces when it covers the other's span in the same file.
    pub shadows: &'static [&'static str],
    /// False for findings about slopzero's own inputs: no directive can hide them.
    pub suppressible: bool,
    /// The default of the rule's configurable limit (`max` in `.slopzero.toml`), if it has one.
    pub max: Option<u32>,
    pub run: Run,
    /// In diff mode, replaces the witness of a new or worsened finding with evidence from the base.
    pub rewitness: Option<fn(head: &Program, base: &Program, &mut Finding)>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Priority {
    /// The program is or may be wrong at runtime, an error is lost, a test proves nothing, or a check is defeated.
    P1,
    /// Rot that makes the next changes harder or less safe: coupling, duplication, type erosion.
    P2,
    /// One function or file harder to read than it must be.
    P3,
    /// Polish.
    P4,
}

impl Priority {
    pub const ALL: [Priority; 4] = [Priority::P1, Priority::P2, Priority::P3, Priority::P4];

    pub fn as_str(self) -> &'static str {
        match self {
            Priority::P1 => "P1",
            Priority::P2 => "P2",
            Priority::P3 => "P3",
            Priority::P4 => "P4",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Priority::P1 => "critical",
            Priority::P2 => "high",
            Priority::P3 => "medium",
            Priority::P4 => "low",
        }
    }

    /// SARIF's `rank`, from 0 to 100.
    pub fn sarif_rank(self) -> f64 {
        match self {
            Priority::P1 => 100.0,
            Priority::P2 => 75.0,
            Priority::P3 => 50.0,
            Priority::P4 => 25.0,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Category {
    Correctness,
    Errors,
    Async,
    Lifecycle,
    Types,
    Tests,
    Architecture,
    Duplication,
    Contracts,
    Readability,
    Comments,
    Integrity,
}

impl Category {
    pub fn as_str(self) -> &'static str {
        match self {
            Category::Correctness => "correctness",
            Category::Errors => "errors",
            Category::Async => "async",
            Category::Lifecycle => "lifecycle",
            Category::Types => "types",
            Category::Tests => "tests",
            Category::Architecture => "architecture",
            Category::Duplication => "duplication",
            Category::Contracts => "contracts",
            Category::Readability => "readability",
            Category::Comments => "comments",
            Category::Integrity => "integrity",
        }
    }
}

/// Where a true finding's fix lands.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Lane {
    /// The fix moves a boundary: a signature other code depends on, a state model, which module owns something.
    Shape,
    /// The fix stays inside one function body.
    Local,
}

impl Lane {
    pub fn as_str(self) -> &'static str {
        match self {
            Lane::Shape => "shape",
            Lane::Local => "local",
        }
    }
}

pub enum Run {
    /// Pattern-matches one file's syntax inside `front`.
    Local(front::LocalCheck),
    /// Reads one Markdown file's lines.
    Markdown(markdown::Check),
    /// A `Local` check on each source file and a `Markdown` check on each Markdown file.
    LocalAndMarkdown(front::LocalCheck, markdown::Check),
    /// Reads the linked program of one snapshot.
    Program(fn(&Program, &mut Vec<Finding>)),
    /// Reads the linked program and what the other rules found in it that the policy keeps, after
    /// shadowing and before suppressions.
    Findings(fn(&Program, &[Finding], &mut Vec<Finding>)),
    /// Compares the head program with the base; runs in diff mode only.
    Delta(fn(&Program, &Program, &mut Vec<Finding>)),
    /// Rules of the TypeScript type checker inside `front`, by their tsrs names.
    TypeAware(&'static [&'static str]),
    /// Emitted by the pipeline itself.
    Core,
}

/// Sorted by id.
pub static RULES: &[&Rule] = &[
    &front::local::ai_artifact_leak::RULE,
    &ai_markdown_slop::RULE,
    &front::local::ai_prose_comment::RULE,
    &front::local::alibi_comment::RULE,
    &front::local::any_type::RULE,
    &front::local::array_callback_return::RULE,
    &front::typecheck::ARRAY_DELETE,
    &front::local::assert_never_throws::RULE,
    &asymmetric_clone_edit::RULE,
    &front::local::async_promise_executor::RULE,
    &front::typecheck::ASYNC_WITHOUT_AWAIT,
    &front::local::await_in_loop::RULE,
    &front::typecheck::AWAIT_NON_PROMISE,
    &barrel_bloat::RULE,
    &bolted_on_parameter::RULE,
    &front::local::boolean_naming::RULE,
    &front::local::boolean_positional_args::RULE,
    &front::local::boolean_state_soup::RULE,
    &branch_accretion::RULE,
    &broken_markdown_table::RULE,
    &call_site_ritual::RULE,
    &front::local::callback_pyramid::RULE,
    &cast_and_probe::RULE,
    &front::local::catastrophic_regex::RULE,
    &front::local::catch_falls_through::RULE,
    &front::local::cognitive_complexity::RULE,
    &front::local::command_injection::RULE,
    &front::local::compat_shim::RULE,
    &complexity_regression::RULE,
    &front::typecheck::CONFUSING_VOID_EXPRESSION,
    &front::local::console_log::RULE,
    &front::local::constant_binary_expression::RULE,
    &front::local::constant_parameter::RULE,
    &front::local::control_flow_as_table::RULE,
    &data_clump::RULE,
    &dead_default::RULE,
    &front::local::deep_nesting::RULE,
    &default_changed::RULE,
    &front::local::defensive_fallback_chain::RULE,
    &deleted_assertion::RULE,
    &deleted_invariant::RULE,
    &deleted_test::RULE,
    &front::typecheck::DEPRECATED_USE,
    &deps_bag::RULE,
    &deps_suppression_density::RULE,
    &front::local::derived_state_effect::RULE,
    &front::local::double_cast::RULE,
    &front::local::dropped_error_cause::RULE,
    &dto_strip::RULE,
    &front::local::duplicate_case::RULE,
    &duplicate_code::RULE,
    &front::local::duplicate_settlement::RULE,
    &front::local::duplicate_store_factory::RULE,
    &front::typecheck::DUPLICATE_TYPE_CONSTITUENT,
    &duplicate_type_shape::RULE,
    &duplicate_union::RULE,
    &front::local::early_let_mutation::RULE,
    &effect_cascade::RULE,
    &front::local::effect_fetch_setstate::RULE,
    &front::local::else_after_exit::RULE,
    &front::local::empty_string_sentinel::RULE,
    &front::local::exclusive_optional_fields::RULE,
    &front::typecheck::EXHAUSTIVE_UNION,
    &front::local::feature_envy::RULE,
    &field_leak::RULE,
    &front::typecheck::FILTER_FIRST,
    &front::local::finally_overrides_error::RULE,
    &front::local::flag_parameter::RULE,
    &front::typecheck::FLOATING_PROMISE,
    &front::local::focused_test::RULE,
    &front::typecheck::FOR_IN_ARRAY,
    &forwarding_chain::RULE,
    &function_churn_thrash::RULE,
    &front::typecheck::GENERATED_EMPTY_OBJECT_TYPE,
    &generated_marker_added::RULE,
    &generic_imports_specific::RULE,
    &god_module::RULE,
    &front::local::history_comment::RULE,
    &front::local::hoist_regex::RULE,
    &front::local::hoistable_inner_function::RULE,
    &front::local::hot_path_allocation::RULE,
    &hotspot_function::RULE,
    &hub_module::RULE,
    &front::local::identical_branches::RULE,
    &front::local::identical_operands::RULE,
    &front::local::identity_mapper::RULE,
    &front::local::ignored_pure_return::RULE,
    &front::typecheck::IMPLIED_EVAL,
    &front::local::import_alias::RULE,
    &front::local::imported_state_mutation::RULE,
    &front::local::impossible_length_check::RULE,
    &front::local::in_narrowing::RULE,
    &front::typecheck::INCOMPATIBLE_ACCESSORS,
    &front::typecheck::INCONSISTENT_RETURN,
    &front::typecheck::INDEX_MEMBERSHIP,
    &inlined_slice_complexity::RULE,
    &interface_churn::RULE,
    &internal_mock::RULE,
    &suppression::INVALID,
    &front::local::json_roundtrip_clone::RULE,
    &layer_inversion::RULE,
    &front::local::leaked_listener::RULE,
    &leaky_seam::RULE,
    &front::local::local_symbol_key::RULE,
    &front::local::log_and_rethrow::RULE,
    &front::local::long_comment::RULE,
    &front::local::long_condition::RULE,
    &front::local::loose_equality::RULE,
    &front::local::low_cohesion_class::RULE,
    &front::local::low_cohesion_module::RULE,
    &front::typecheck::MANUAL_STARTS_ENDS_WITH,
    &front::local::map_without_return::RULE,
    &front::typecheck::MEANINGLESS_VOID,
    &front::local::micro_helper_fragmentation::RULE,
    &front::local::mirrored_expectation::RULE,
    &misplaced_export::RULE,
    &missing_abort_propagation::RULE,
    &front::local::missing_jsx_key::RULE,
    &front::typecheck::MISUSED_PROMISE,
    &front::typecheck::MISUSED_SPREAD,
    &front::typecheck::MIXED_ENUM,
    &front::typecheck::MIXED_PLUS_OPERANDS,
    &front::local::mixed_positional_options::RULE,
    &front::local::mixed_responsibility_name::RULE,
    &module_cycle::RULE,
    &front::local::module_state::RULE,
    &front::local::monkey_patch::RULE,
    &moved_and_modified::RULE,
    &front::typecheck::MUTABLE_PRIVATE_FIELD,
    &mutating_query::RULE,
    &front::local::narration_comment::RULE,
    &near_duplicate::RULE,
    &near_duplicate_type::RULE,
    &front::local::nested_ternary::RULE,
    &front::typecheck::NON_INSTANCE_ASSIGNMENT,
    &front::local::non_null_assertion::RULE,
    &front::typecheck::NULLISH_DEFAULT_OPPORTUNITY,
    &front::typecheck::OBJECT_TO_STRING,
    &front::typecheck::OPTIONAL_CHAIN_OPPORTUNITY,
    &optional_spread_ritual::RULE,
    &optionality_regression::RULE,
    &front::local::over_mocked_test::RULE,
    &front::local::overlapping_cleanup::RULE,
    &package_cycle::RULE,
    &front::local::param_mutation::RULE,
    &front::PARSE_ERROR,
    &patch_pileup::RULE,
    &persisted_rmw_across_await::RULE,
    &phantom_option_member::RULE,
    &pr_oversized::RULE,
    &front::local::predicate_returns_non_boolean::RULE,
    &front::local::promise_constructor_antipattern::RULE,
    &prop_drilling::RULE,
    &front::local::prototype_pollution_key::RULE,
    &pure_forwarder::RULE,
    &front::local::race_timer_leak::RULE,
    &front::local::raw_sql::RULE,
    &front::typecheck::REDUCE_INITIALIZER_CAST,
    &front::typecheck::REDUNDANT_BOOLEAN_COMPARISON,
    &front::local::redundant_state_flag::RULE,
    &front::typecheck::REDUNDANT_TYPE_CONSTITUENT,
    &front::typecheck::REJECT_NON_ERROR,
    &front::local::repeated_condition::RULE,
    &repeated_dispatch::RULE,
    &front::local::repeated_literal::RULE,
    &reset_effect::RULE,
    &front::local::rethrow_only_catch::RULE,
    &front::typecheck::RETURN_THIS_TYPE,
    &front::local::rollback_array::RULE,
    &front::local::roundtrip_conversion::RULE,
    &front::local::rules_of_hooks::RULE,
    &scattered_env_read::RULE,
    &front::local::sequential_await::RULE,
    &shotgun_surgery::RULE,
    &sibling_adapter_clone::RULE,
    &sibling_naming::RULE,
    &front::local::side_effect_ternary::RULE,
    &front::local::silent_guard::RULE,
    &single_implementation_interface::RULE,
    &front::local::single_use_alias::RULE,
    &front::typecheck::SINGLE_USE_TYPE_PARAMETER,
    &front::local::skipped_test::RULE,
    &softened_failure::RULE,
    &front::local::speculative_option::RULE,
    &stacked_retry::RULE,
    &front::local::stale_check_after_await::RULE,
    &stale_comment_reference::RULE,
    &front::local::stale_parameter_doc::RULE,
    &state_accretion::RULE,
    &state_explosion::RULE,
    &front::local::stateless_class::RULE,
    &strictness_regression::RULE,
    &front::local::stringly_typed_params::RULE,
    &front::local::stub_implementation::RULE,
    &front::local::stuck_inflight_flag::RULE,
    &suppression_added::RULE,
    &suppression_cluster::RULE,
    &surface_growth::RULE,
    &front::local::swallowed_error::RULE,
    &swapped_arguments::RULE,
    &front::local::switch_fallthrough::RULE,
    &front::local::sync_named_async::RULE,
    &sync_to_async::RULE,
    &tangle::RULE,
    &front::local::tautological_assertion::RULE,
    &front::local::tautological_jsdoc::RULE,
    &front::local::template_curly_in_string::RULE,
    &temporal_coupling::RULE,
    &test_app_source_import::RULE,
    &test_double_in_prod_type::RULE,
    &front::local::test_mode_branch::RULE,
    &test_only_export::RULE,
    &test_without_assertion::RULE,
    &front::local::then_chain::RULE,
    &front::local::then_truthiness::RULE,
    &front::typecheck::THROW_NON_ERROR,
    &front::local::time_in_test::RULE,
    &toctou_across_await::RULE,
    &front::local::todo_without_link::RULE,
    &front::local::too_many_positional::RULE,
    &front::local::trivial_test::RULE,
    &front::local::try_named_throws::RULE,
    &front::local::ts_ignore::RULE,
    &front::local::type_assertion::RULE,
    &type_widening_regression::RULE,
    &front::local::unawaited_async_assertion::RULE,
    &front::typecheck::UNAWAITED_RETURN_IN_TRY,
    &front::typecheck::UNBOUND_METHOD,
    &front::local::unbounded_concurrency::RULE,
    &front::local::unchecked_cast_helper::RULE,
    &front::typecheck::UNCHECKED_REJECTION_PARAMETER,
    &uncleaned_resource::RULE,
    &front::local::uncleared_interval::RULE,
    &unit_mismatch::RULE,
    &front::local::unload_listener::RULE,
    &front::typecheck::UNNECESSARY_CONDITION,
    &unnecessary_export_hop::RULE,
    &front::typecheck::UNNECESSARY_QUALIFIER,
    &front::typecheck::UNNECESSARY_TEMPLATE_EXPRESSION,
    &front::typecheck::UNNECESSARY_TYPE_ARGUMENTS,
    &front::typecheck::UNNECESSARY_TYPE_ASSERTION,
    &front::typecheck::UNNECESSARY_TYPE_CONVERSION,
    &unpassed_prop::RULE,
    &front::local::unreachable_code::RULE,
    &front::local::unreasoned_disable::RULE,
    &front::local::unreleased_reader::RULE,
    &unresolved_import::RULE,
    &front::typecheck::UNSAFE_ANY_LEAK,
    &front::typecheck::UNSAFE_ARGUMENT,
    &front::typecheck::UNSAFE_ENUM_ASSIGNMENT,
    &front::typecheck::UNSAFE_ENUM_COMPARISON,
    &front::local::unsafe_html_sink::RULE,
    &front::local::unsafe_negation::RULE,
    &front::typecheck::UNSAFE_TEMPLATE_VALUE,
    &front::typecheck::UNSAFE_TYPE_ASSERTION,
    &front::typecheck::UNSAFE_UNARY_MINUS,
    &front::typecheck::UNSORTED_ARRAY_SORT,
    &front::local::unstable_store_args::RULE,
    &front::local::unthrowing_try::RULE,
    &front::local::unused_binding::RULE,
    &unused_export::RULE,
    &unused_file::RULE,
    &front::local::unused_parameter::RULE,
    &unused_result::RULE,
    &suppression::UNUSED,
    &front::local::unvalidated_parse::RULE,
    &front::typecheck::USELESS_DEFAULT_ASSIGNMENT,
    &front::local::vague_error_message::RULE,
    &front::local::variable_shadowing::RULE,
    &front::local::wall_clock_assertion::RULE,
    &front::local::weak_assertions::RULE,
    &front::local::weak_boundary_type::RULE,
    &front::local::workaround_without_link::RULE,
    &front::local::wrapper_registry::RULE,
    &write_only_field::RULE,
    &front::local::zombie_branch::RULE,
];

/// Each production function of the head with the base's function of the same file and anchor,
/// where the anchor names one function only in both.
fn same_functions<'p>(head: &'p Program, base: &'p Program) -> Vec<(&'p RepoPath, &'p Function, &'p Function)> {
    let by_anchor = |program: &'p Program| {
        let mut out: BTreeMap<(&'p RepoPath, &'p str), Option<&'p Function>> = BTreeMap::new();
        for facts in program.files.iter().filter(|f| f.kind == FileKind::Source) {
            for function in &facts.functions {
                out.entry((&facts.path, function.anchor.as_str())).and_modify(|f| *f = None).or_insert(Some(function));
            }
        }
        out
    };
    let before = by_anchor(base);
    by_anchor(head).into_iter().filter_map(|((path, anchor), function)| Some((path, function?, (*before.get(&(path, anchor))?)?))).collect()
}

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
            for shadowed in rule.shadows {
                assert!(RULES.iter().any(|r| r.id == *shadowed && r.id != rule.id), "{} shadows unknown rule {shadowed}", rule.id);
            }
        }
    }

    #[test]
    fn rules_doc_matches_registry() {
        let mut listed = std::collections::BTreeMap::new();
        for line in include_str!("../../docs/rules.md").lines() {
            let mut cells = line.split('|').map(str::trim).skip(1);
            let (Some(id), Some(priority), Some(lane), Some(category)) = (cells.next(), cells.next(), cells.next(), cells.next()) else {
                continue;
            };
            let Some(id) = id.strip_prefix('`').and_then(|id| id.strip_suffix('`')) else { continue };
            assert!(listed.insert(id, (priority, lane, category)).is_none(), "docs/rules.md lists `{id}` twice");
        }
        for rule in RULES {
            let expected = (rule.priority.as_str(), rule.lane.as_str(), rule.category.as_str());
            assert_eq!(listed.remove(rule.id), Some(expected), "docs/rules.md must list `{}` as {expected:?}", rule.id);
        }
        assert!(listed.is_empty(), "docs/rules.md lists rules that do not exist: {listed:?}");
    }

    #[test]
    fn readme_counts_rules_by_category() {
        let readme = include_str!("../../README.md");
        assert!(readme.contains(&format!("slopzero has {} rules", RULES.len())), "README.md must give the number of rules");
        let mut counted = std::collections::BTreeMap::new();
        for line in readme.lines() {
            let mut cells = line.split('|').map(str::trim).skip(1);
            let (Some(category), Some(Ok(count))) = (cells.next(), cells.next().map(str::parse::<usize>)) else { continue };
            counted.insert(category, count);
        }
        let mut actual = std::collections::BTreeMap::new();
        for rule in RULES {
            *actual.entry(rule.category.as_str()).or_insert(0) += 1;
        }
        assert_eq!(counted, actual, "README.md's rule count per category");
    }
}
