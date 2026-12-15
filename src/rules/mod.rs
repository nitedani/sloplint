//! The one list of what slopzero checks. `--list-rules`, every rule-id validation, SARIF and severities read it.

mod ai_markdown_slop;
mod asymmetric_clone_edit;
mod barrel_bloat;
mod bolted_on_parameter;
mod branch_accretion;
mod broken_markdown_table;
mod bundle_cut;
mod call_site_ritual;
mod cast_and_probe;
mod complexity_regression;
mod constant_dial;
mod constant_parameter;
pub(crate) mod constructor_projection;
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
mod flow_protocol;
mod flow_react;
mod flow_regex;
mod flow_taint;
mod flow_value;
mod forwarding_chain;
mod function_churn_thrash;
pub mod generated_encoder;
mod generated_marker_added;
mod generic_imports_specific;
mod god_module;
mod hotspot_function;
mod hub_module;
pub(crate) mod import_emission;
mod impossible_states;
pub(crate) mod index_policy;
mod inlined_slice_complexity;
mod interface_churn;
mod internal_mock;
pub mod issue_path;
mod layer_inversion;
mod leaky_seam;
pub mod length_unit;
pub mod lexicon;
pub(crate) mod listener_dispatch;
pub(crate) mod literal_catalog;
mod mined;
mod misplaced_export;
mod missing_abort_propagation;
pub mod module_cycle;
mod moved_and_modified;
mod mutating_query;
mod near_duplicate;
mod near_duplicate_type;
mod optional_spread_ritual;
mod optionality_regression;
mod pack_modules;
mod package_cycle;
mod patch_pileup;
mod persisted_rmw_across_await;
mod phantom_option_member;
pub(crate) mod pr_oversized;
pub(crate) mod proofs;
mod prop_drilling;
mod pure_forwarder;
pub(crate) mod regexp_language;
mod repeated_dispatch;
mod reset_effect;
pub(crate) mod response_encoding;
pub(crate) mod retry_protocol;
mod scattered_env_read;
mod shotgun_surgery;
mod sibling_adapter_clone;
mod sibling_naming;
mod single_implementation_interface;
mod softened_failure;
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
pub(crate) mod transaction;
mod type_widening_regression;
mod uncleaned_resource;
pub mod uncleared_interval;
mod unit_mismatch;
mod unnecessary_export_hop;
mod unpassed_prop;
mod unresolved_import;
mod unused_export;
mod unused_file;
mod unused_result;
pub(crate) mod wire_identity;
mod write_only_field;

use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};
use crate::front;
use crate::markdown;
use crate::model::{FileKind, Function, FunctionId, Profile, Program, RepoPath};
use serde::Deserialize;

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
    pub rewitness: Option<fn(&Correspondence, &mut Finding)>,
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
    /// A `Local` check on each source file, and a `Program` check for what one file's syntax cannot decide.
    LocalAndProgram(front::LocalCheck, fn(&Program, &mut Vec<Finding>)),
    /// Reads the linked program and what the other rules found in it that the policy keeps, after
    /// shadowing and before suppressions.
    Findings(fn(&Program, &[Finding], &mut Vec<Finding>)),
    /// Compares the head program with the base; runs in diff mode only.
    Delta(fn(&Correspondence, &mut Vec<Finding>)),
    /// Rules of the TypeScript type checker inside `front`, by their tsrs names.
    TypeAware(&'static [&'static str]),
    /// An arm of a syntax pack inside `front`: the pack's one walk over a file reports for each of its rules.
    Pack(front::local::Pack),
    /// Emitted by the pipeline itself.
    Core,
}

/// A rule of a flow engine: it reports the `program.flow.findings` of one `FlowKind`, with their traces.
macro_rules! flow_rule {
    ($name:ident, $id:literal, $kind:ident, $priority:ident, $category:ident, $lane:ident, $summary:literal, $help:literal) => {
        pub static $name: $crate::rules::Rule = $crate::rules::Rule {
            id: $id,
            summary: $summary,
            help: $help,
            profile: None,
            priority: $crate::rules::Priority::$priority,
            category: $crate::rules::Category::$category,
            lane: $crate::rules::Lane::$lane,
            shadows: &[],
            suppressible: true,
            max: None,
            run: $crate::rules::Run::Program({
                fn run(program: &$crate::model::Program, out: &mut Vec<$crate::finding::Finding>) {
                    $crate::flow::report::emit(program, $crate::model::FlowKind::$kind, &$name, out);
                }
                run
            }),
            rewitness: None,
        };
    };
}
pub(crate) use flow_rule;

/// A rule decided by an arm of a syntax pack's walk.
macro_rules! pack_rule {
    ($name:ident, $id:literal, $pack:ident, $priority:ident, $category:ident, $lane:ident, $summary:literal, $help:literal) => {
        pub static $name: $crate::rules::Rule = $crate::rules::Rule {
            id: $id,
            summary: $summary,
            help: $help,
            profile: None,
            priority: $crate::rules::Priority::$priority,
            category: $crate::rules::Category::$category,
            lane: $crate::rules::Lane::$lane,
            shadows: &[],
            suppressible: true,
            max: None,
            run: $crate::rules::Run::Pack($crate::front::local::Pack::$pack),
            rewitness: None,
        };
    };
}
pub(crate) use pack_rule;

/// Sorted by id.
pub static RULES: &[&Rule] = &[
    &proofs::ABSENT_CONSUMER_BREAK,
    &front::local::pack_react::ACCIDENTAL_THENABLE_PROPERTY,
    &front::local::pack_modules::ACCUMULATING_SPREAD_IN_LOOP,
    &front::local::ai_artifact_leak::RULE,
    &ai_markdown_slop::RULE,
    &front::local::ai_prose_comment::RULE,
    &flow_value::ALIASED_INPUT_MUTATION,
    &front::local::alibi_comment::RULE,
    &flow_protocol::AMBIENT_STATE_ACROSS_AWAIT,
    &front::local::any_type::RULE,
    &front::local::pack_operators::ARRAY_CALLBACK_EXTRA_ARGS,
    &front::local::array_callback_return::RULE,
    &front::typecheck::ARRAY_DELETE,
    &front::local::pack_operators::ARRAY_FILL_SHARED_REFERENCE,
    &front::local::pack_react::ARRAY_INDEX_AS_JSX_KEY,
    &proofs::ARRAY_LENGTH_STRING_INVALIDATION,
    &front::local::assert_never_throws::RULE,
    &front::local::pack_bindings::ASSIGNMENT_IN_CONDITION,
    &asymmetric_clone_edit::RULE,
    &proofs::ASYNC_GENERATOR_CANCEL_DEADLOCK,
    &front::local::async_promise_executor::RULE,
    &proofs::ASYNC_PUBLICATION_BARRIER_RACE,
    &front::local::mined_rules::ASYNC_READ_BEFORE_AWAIT,
    &front::typecheck::ASYNC_WITHOUT_AWAIT,
    &front::local::await_in_loop::RULE,
    &front::local::pack_react::AWAIT_INSIDE_PROMISE_COMBINATOR,
    &front::typecheck::AWAIT_NON_PROMISE,
    &proofs::BACKING_BUFFER_RETENTION,
    &front::local::pack_operators::BAD_BITWISE_OR_XOR_POWER,
    &barrel_bloat::RULE,
    &bolted_on_parameter::RULE,
    &front::local::boolean_naming::RULE,
    &front::local::boolean_positional_args::RULE,
    &front::local::boolean_state_soup::RULE,
    &front::local::pack_operators::BOXED_PRIMITIVE_WRAPPER,
    &branch_accretion::RULE,
    &front::local::pack_react::BROKEN_ACCESSIBILITY_MARKUP,
    &front::local::pack_operators::BROKEN_COMPARISON_CHAIN_OR_RANGE,
    &front::local::pack_operators::BROKEN_DATE_OR_BUFFER_API,
    &broken_markdown_table::RULE,
    &flow_regex::BROKEN_REGEX,
    &flow_value::BROKEN_SORT_COMPARATOR,
    &call_site_ritual::RULE,
    &front::local::callback_pyramid::RULE,
    &proofs::CAPTURED_GENERATED_CONSTANT,
    &cast_and_probe::RULE,
    &front::local::catastrophic_regex::RULE,
    &front::local::catch_falls_through::RULE,
    &proofs::CI_TYPECHECK_BLIND_SPOT,
    &proofs::CLAMPED_TIMER_RESET_CYCLE,
    &front::local::pack_operators::COERCING_GLOBAL_ISNAN_ISFINITE,
    &front::local::cognitive_complexity::RULE,
    &front::local::pack_operators::COLLECTION_MISUSE,
    &front::local::command_injection::RULE,
    &front::local::compat_shim::RULE,
    &complexity_regression::RULE,
    &proofs::CONCURRENT_SCOPE_OWNERSHIP_LEAK,
    &front::local::pack_tests::CONCURRENT_SNAPSHOT_WITHOUT_LOCAL_CONTEXT,
    &front::local::pack_tests::CONDITIONAL_EXPECT_IN_TEST,
    &front::typecheck::CONFUSING_VOID_EXPRESSION,
    &front::local::console_log::RULE,
    &front::local::pack_modules::CONST_ENUM_HAZARD,
    &front::local::constant_binary_expression::RULE,
    &constant_parameter::RULE,
    &front::local::control_flow_as_table::RULE,
    &front::local::pack_react::CONTROLLED_INPUT_WITHOUT_HANDLER,
    &proofs::CRASH_UNSAFE_PERSISTENCE,
    &proofs::CYCLIC_NEXT_HOP_RECONSTRUCTION,
    &data_clump::RULE,
    &front::local::pillar2_bugs::DATE_MONTH_ZERO_INDEXED_BUG,
    &front::local::mined_rules::DATE_UTC_TWO_DIGIT_YEAR,
    &dead_default::RULE,
    &flow_value::DEAD_OVERWRITE_BEFORE_READ,
    &front::local::pack_bindings::DEBUGGER_STATEMENT,
    &front::local::deep_nesting::RULE,
    &default_changed::RULE,
    &front::local::defensive_fallback_chain::RULE,
    &front::local::mined_rules::DEFENSIVE_OPTIONAL_CHAIN_AFTER_ASSERT,
    &flow_protocol::DELAYED_REJECTION,
    &deleted_assertion::RULE,
    &deleted_invariant::RULE,
    &deleted_test::RULE,
    &front::local::pack_bindings::DEPRECATED_JS_CONSTRUCT,
    &front::typecheck::DEPRECATED_USE,
    &deps_bag::RULE,
    &deps_suppression_density::RULE,
    &front::local::derived_state_effect::RULE,
    &proofs::DESTRUCTURING_ELISION_SLOT_SHIFT,
    &flow_react::DIRECT_STATE_OR_PROP_MUTATION,
    &index_policy::RULE,
    &front::local::double_cast::RULE,
    &flow_protocol::DROPPED_CALLBACK_PROMISE,
    &flow_protocol::DROPPED_DISPOSER,
    &front::local::dropped_error_cause::RULE,
    &proofs::DST_ELAPSED_TIME_DRIFT,
    &dto_strip::RULE,
    &front::local::unprecedented_bugs::DUAL_PACKAGE_INSTANCEOF,
    &front::local::duplicate_case::RULE,
    &duplicate_code::RULE,
    &constructor_projection::RULE,
    &front::local::pack_bindings::DUPLICATE_ENUM_VALUE,
    &front::local::pack_react::DUPLICATE_JSX_PROP,
    &listener_dispatch::RULE,
    &literal_catalog::RULE,
    &front::local::pack_bindings::DUPLICATE_OBJECT_OR_CLASS_MEMBER,
    &regexp_language::RULE,
    &retry_protocol::RULE,
    &front::local::duplicate_settlement::RULE,
    &front::local::duplicate_store_factory::RULE,
    &front::local::pack_tests::DUPLICATE_TEST_TITLE_OR_HOOK,
    &front::typecheck::DUPLICATE_TYPE_CONSTITUENT,
    &duplicate_type_shape::RULE,
    &duplicate_union::RULE,
    &bundle_cut::RULE,
    &front::local::early_let_mutation::RULE,
    &mined::EDGE_TOP_LEVEL_NODE_IMPORT,
    &effect_cascade::RULE,
    &front::local::effect_fetch_setstate::RULE,
    &front::local::else_after_exit::RULE,
    &front::local::pack_bindings::EMPTY_CONTROL_BLOCK,
    &front::local::pack_bindings::EMPTY_DESTRUCTURING_PATTERN,
    &front::local::empty_string_sentinel::RULE,
    &flow_value::ERROR_ENUMERATION_LOSS,
    &flow_taint::EVAL_OR_SCRIPT_URL,
    &front::local::exclusive_optional_fields::RULE,
    &proofs::EXHAUSTED_RETRY_INPUT,
    &front::typecheck::EXHAUSTIVE_UNION,
    &flow_value::EXPLICIT_UNDEFINED_OVERRIDE,
    &front::local::pack_tests::EXPORT_OR_HOISTING_BUG_IN_TEST,
    &front::local::mined_rules::FALSY_CACHE_LOOKUP,
    &flow_value::FALSY_CAUGHT_VALUE,
    &front::local::mined_rules::FANOUT_SHARED_MUTABLE_PAYLOAD,
    &proofs::FASTPATH_TRANSCRIPT_DIVERGENCE,
    &front::local::feature_envy::RULE,
    &field_leak::RULE,
    &front::typecheck::FILTER_FIRST,
    &front::local::finally_overrides_error::RULE,
    &front::local::flag_parameter::RULE,
    &front::typecheck::FLOATING_PROMISE,
    &front::local::focused_test::RULE,
    &front::typecheck::FOR_IN_ARRAY,
    &proofs::FORM_VALUE_REDECODE,
    &forwarding_chain::RULE,
    &proofs::FRAGMENTED_PERMIT_DEADLOCK,
    &function_churn_thrash::RULE,
    &front::typecheck::GENERATED_EMPTY_OBJECT_TYPE,
    &generated_marker_added::RULE,
    &front::local::pack_bindings::GENERATOR_WITHOUT_YIELD,
    &generic_imports_specific::RULE,
    &flow_taint::GLOB_PATTERN_INJECTION,
    &god_module::RULE,
    &proofs::HALF_OPEN_RANGE_ROUNDING,
    &front::local::mined_rules::HARDCODED_POSIX_PATH_SPLIT,
    &front::local::pack_text::HARDCODED_SECRET,
    &proofs::HISTOGRAM_BUCKET_CONSERVATION,
    &front::local::history_comment::RULE,
    &front::local::hoist_regex::RULE,
    &front::local::hoistable_inner_function::RULE,
    &front::local::hot_path_allocation::RULE,
    &hotspot_function::RULE,
    &front::local::astra_wave2::HTML_NESTED_INTERACTIVE_HYDRATION,
    &front::local::mined_rules::HTTP_HEADER_CASE_OR_MEDIA_TYPE,
    &proofs::HTTP_NEGOTIATION_SPECIFICITY_BUG,
    &hub_module::RULE,
    &front::local::identical_branches::RULE,
    &front::local::identical_operands::RULE,
    &front::local::identity_mapper::RULE,
    &front::local::ignored_pure_return::RULE,
    &front::local::pack_bindings::IMMUTABLE_BINDING_REASSIGNMENT,
    &front::typecheck::IMPLIED_EVAL,
    &front::local::import_alias::RULE,
    &front::local::imported_state_mutation::RULE,
    &front::local::impossible_length_check::RULE,
    &impossible_states::RULE,
    &front::local::in_narrowing::RULE,
    &front::typecheck::INCOMPATIBLE_ACCESSORS,
    &flow_taint::INCOMPLETE_URL_HOST_CHECK,
    &front::typecheck::INCONSISTENT_RETURN,
    &proofs::INCREMENTAL_LINE_BREAK_DRIFT,
    &front::typecheck::INDEX_MEMBERSHIP,
    &issue_path::INHERITED_ERROR_NODE,
    &inlined_slice_complexity::RULE,
    &interface_churn::RULE,
    &internal_mock::RULE,
    &front::local::pack_bindings::INVALID_BUILTIN_CALL_OR_NEW,
    &front::local::pack_bindings::INVALID_CONSTRUCTOR_OR_SETTER_RETURN,
    &front::local::pack_tests::INVALID_DESCRIBE_CALLBACK,
    &flow_react::INVALID_DOM_EVENT_USAGE,
    &front::local::pack_tests::INVALID_EXPECT_CALL,
    &front::local::pack_operators::INVALID_FETCH_OPTIONS,
    &flow_value::INVALID_LOOP_DIRECTION,
    &front::local::pack_operators::INVALID_NAN_OR_NEG_ZERO_CHECK,
    &front::local::pack_react::INVALID_PROMISE_COMBINATOR_ARGS,
    &front::local::pack_bindings::INVALID_SUPER_USAGE,
    &suppression::INVALID,
    &proofs::JSON_POINTER_RESOLUTION_BUG,
    &front::local::json_roundtrip_clone::RULE,
    &layer_inversion::RULE,
    &front::local::pack_react::LEAKED_JSX_RENDER_VALUE,
    &front::local::leaked_listener::RULE,
    &leaky_seam::RULE,
    &proofs::LEASE_DEADLINE_GAP,
    &front::local::pack_modules::LIBRARY_PROCESS_EXIT,
    &front::local::local_symbol_key::RULE,
    &front::local::log_and_rethrow::RULE,
    &proofs::LOGICAL_CLOCK_ID_REUSE,
    &front::local::long_comment::RULE,
    &front::local::long_condition::RULE,
    &flow_value::LOOP_MUTATION_INDEX_SKIP,
    &front::local::loose_equality::RULE,
    &flow_value::LOSSY_JSON_STRINGIFY,
    &flow_value::LOSSY_SPLIT_INDEX,
    &front::local::low_cohesion_class::RULE,
    &front::local::low_cohesion_module::RULE,
    &front::typecheck::MANUAL_STARTS_ENDS_WITH,
    &front::local::map_without_return::RULE,
    &flow_value::MEANINGFUL_FALSY_CONFLATION,
    &front::typecheck::MEANINGLESS_VOID,
    &proofs::MEMO_CACHE_KEY_OMISSION,
    &front::local::micro_helper_fragmentation::RULE,
    &front::local::mirrored_expectation::RULE,
    &front::local::mined_rules::MISMATCHED_TIMER_CLEANUP,
    &misplaced_export::RULE,
    &front::local::pack_operators::MISREFACTORED_ASSIGN_OP,
    &proofs::MISSED_INITIAL_ABORT,
    &missing_abort_propagation::RULE,
    &generated_encoder::RULE,
    &front::local::pack_bindings::MISSING_GETTER_RETURN,
    &front::local::missing_jsx_key::RULE,
    &pack_modules::MISSING_OR_INVALID_NAMED_IMPORT,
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
    &proofs::MULTIVALUE_FIELD_LOSS,
    &pack_modules::MUTABLE_ESM_EXPORT,
    &front::typecheck::MUTABLE_PRIVATE_FIELD,
    &mutating_query::RULE,
    &proofs::NAMESPACE_DEFAULT_SUBSTITUTION,
    &front::local::narration_comment::RULE,
    &near_duplicate::RULE,
    &near_duplicate_type::RULE,
    &front::local::nested_ternary::RULE,
    &mined::NODE_ENGINE_UNSUPPORTED_API,
    &flow_regex::NON_GLOBAL_REGEX_IN_ALL_METHOD,
    &front::typecheck::NON_INSTANCE_ASSIGNMENT,
    &front::local::pack_modules::NON_NULL_ASSERTED_CHAIN_OR_COALESCE,
    &front::local::non_null_assertion::RULE,
    &flow_value::NULL_DEREF_ON_FEASIBLE_PATH,
    &flow_value::NULLABLE_GUARD_GAP_ON_ANY,
    &front::typecheck::NULLISH_DEFAULT_OPPORTUNITY,
    &flow_value::NUMERIC_CONTRACT_VIOLATION,
    &front::local::pack_operators::NUMERIC_PRECISION_LOSS,
    &front::local::pillar2_bugs::OBJECT_ASSIGN_PROTO_HIJACK,
    &front::typecheck::OBJECT_TO_STRING,
    &front::typecheck::OPTIONAL_CHAIN_OPPORTUNITY,
    &optional_spread_ritual::RULE,
    &optionality_regression::RULE,
    &proofs::ORPHANED_RESPONSE_COMPLETION,
    &front::local::over_mocked_test::RULE,
    &front::local::overlapping_cleanup::RULE,
    &package_cycle::RULE,
    &front::local::param_mutation::RULE,
    &front::PARSE_ERROR,
    &flow_value::PARTIAL_FUNCTION_ON_EXTERNAL_TEXT,
    &patch_pileup::RULE,
    &flow_taint::PATH_TRAVERSAL_FS_SINK,
    &persisted_rmw_across_await::RULE,
    &phantom_option_member::RULE,
    &proofs::POST_FLUSH_CURSOR_SKIP,
    &pr_oversized::RULE,
    &front::local::predicate_returns_non_boolean::RULE,
    &flow_taint::PREFIX_CONTAINMENT_WITHOUT_BOUNDARY,
    &front::local::pillar2_bugs::PROMISE_ALL_PARTIAL_RESOURCE_LEAK,
    &front::local::promise_constructor_antipattern::RULE,
    &front::local::pack_react::PROMISE_EXECUTOR_RETURN,
    &front::local::pack_react::PROMISE_FINALLY_RETURN_VALUE,
    &prop_drilling::RULE,
    &flow_value::PROTOTYPE_CHAIN_LOOKUP,
    &front::local::prototype_pollution_key::RULE,
    &pure_forwarder::RULE,
    &proofs::QUOTED_METRIC_DESCRIPTION_LOSS,
    &front::local::race_timer_leak::RULE,
    &front::local::raw_sql::RULE,
    &front::local::pack_react::REACT_BROKEN_OR_DEPRECATED_API,
    &front::typecheck::REDUCE_INITIALIZER_CAST,
    &front::local::redundant_array_pass::RULE,
    &front::typecheck::REDUNDANT_BOOLEAN_COMPARISON,
    &crate::plan::stable_sort::RULE,
    &front::local::redundant_state_flag::RULE,
    &front::typecheck::REDUNDANT_TYPE_CONSTITUENT,
    &flow_protocol::REENTRANT_ACQUIRE,
    &proofs::REENTRANT_ONCE_CALLBACK,
    &proofs::REENTRANT_REVIVER_PATH_POLLUTION,
    &front::local::pillar2_bugs::REGEXP_UNESCAPED_DYNAMIC_INPUT,
    &front::typecheck::REJECT_NON_ERROR,
    &flow_react::RENDER_PHASE_IMPURITY_OR_REF_ACCESS,
    &front::local::mined_rules::REPEATED_BRANCH_SUBEXPRESSION,
    &front::local::repeated_condition::RULE,
    &repeated_dispatch::RULE,
    &crate::plan::batch_remove::RULE,
    &front::local::repeated_literal::RULE,
    &response_encoding::RULE,
    &proofs::REPLACEMENT_TEMPLATE_DRIFT,
    &flow_taint::REQUEST_FORGERY,
    &reset_effect::RULE,
    &flow_protocol::RESOURCE_LEAK_ON_ERROR_PATH,
    &front::local::rethrow_only_catch::RULE,
    &front::typecheck::RETURN_THIS_TYPE,
    &proofs::REUSED_EQUALITY_MATCH,
    &front::local::rollback_array::RULE,
    &front::local::roundtrip_conversion::RULE,
    &proofs::ROUTE_HOOK_PATHNAME_MISMATCH,
    &front::local::rules_of_hooks::RULE,
    &proofs::SAME_VALUE_ZERO_FOLDING,
    &scattered_env_read::RULE,
    &import_emission::RULE,
    &proofs::SCHEMA_ALLOF_FALSE_ACCEPT,
    &length_unit::RULE,
    &front::local::pack_bindings::SELF_ASSIGNMENT,
    &pack_modules::SELF_IMPORT,
    &front::local::sequential_await::RULE,
    &front::local::mined_rules::SET_COOKIE_HEADER_OVERWRITE,
    &proofs::SHADOWED_CONDITIONAL_EXPORT,
    &front::local::pack_bindings::SHADOWED_RESTRICTED_NAME,
    &front::local::mined_rules::SHALLOW_CLONE_NESTED_MUTABLE,
    &flow_value::SHARED_CONSTANT_MUTATION,
    &shotgun_surgery::RULE,
    &sibling_adapter_clone::RULE,
    &sibling_naming::RULE,
    &front::local::side_effect_ternary::RULE,
    &front::local::silent_guard::RULE,
    &single_implementation_interface::RULE,
    &flow_value::SINGLE_ITERATION_LOOP,
    &front::local::single_use_alias::RULE,
    &front::typecheck::SINGLE_USE_TYPE_PARAMETER,
    &front::local::skipped_test::RULE,
    &front::local::wave3_bugs::SOCKET_ONCE_LISTENER_LEAK,
    &softened_failure::RULE,
    &proofs::SOURCEMAP_WRAPPER_OFFSET_DRIFT,
    &front::local::pack_bindings::SPARSE_ARRAY_HOLE,
    &speculative_option::RULE,
    &proofs::SPENT_THROTTLE_HANDLE,
    &front::local::mined_rules::SPREAD_CONCAT_THEN_ITERATE,
    &proofs::SQL_DROPPED_LIMIT_ZERO,
    &proofs::SQL_UPSERT_CONFLICT_TRUNCATION,
    &proofs::SSR_HYDRATION_MARKER_MISMATCH,
    &front::local::astra_wave2::SSR_NONDETERMINISTIC_RENDER,
    &stacked_retry::RULE,
    &front::local::pillar2_bugs::STALE_ASYNC_STATE_OVERWRITE,
    &front::local::stale_check_after_await::RULE,
    &stale_comment_reference::RULE,
    &proofs::STALE_HANDLE_REMOVAL_NOTIFY,
    &front::local::stale_parameter_doc::RULE,
    &front::local::delivery::RULE,
    &flow_react::STALE_STATE_IN_DEFERRED_CALLBACK,
    &front::local::pack_tests::STANDALONE_EXPECT_OUTSIDE_TEST,
    &state_accretion::RULE,
    &state_explosion::RULE,
    &flow_regex::STATEFUL_REGEX_LASTINDEX,
    &front::local::stateless_class::RULE,
    &flow_protocol::STREAM_PIPE_UNHANDLED_ERROR,
    &proofs::STREAM_PREMATURE_WRITE_BEFORE_DRAIN,
    &proofs::STRICT_MODE_EFFECT_REPLAY_DRIFT,
    &strictness_regression::RULE,
    &front::local::pack_operators::STRING_CASE_OR_CHAR_MISMATCH,
    &front::local::stringly_typed_params::RULE,
    &front::local::stub_implementation::RULE,
    &front::local::stuck_inflight_flag::RULE,
    &proofs::SUBSCRIBE_GAP_STALE_SNAPSHOT,
    &proofs::SUPERSEDED_STREAM_WRITE,
    &suppression_added::RULE,
    &suppression_cluster::RULE,
    &surface_growth::RULE,
    &front::local::swallowed_error::RULE,
    &swapped_arguments::RULE,
    &front::local::switch_fallthrough::RULE,
    &proofs::SYMBOL_LOG_REDACTION_BYPASS,
    &flow_protocol::SYNC_IO_IN_ASYNC_HANDLER,
    &front::local::sync_named_async::RULE,
    &sync_to_async::RULE,
    &tangle::RULE,
    &front::local::tautological_assertion::RULE,
    &front::local::tautological_jsdoc::RULE,
    &front::local::template_curly_in_string::RULE,
    &temporal_coupling::RULE,
    &front::local::pack_bindings::TEMPORAL_DEAD_ZONE_READ,
    &test_app_source_import::RULE,
    &test_double_in_prod_type::RULE,
    &front::local::test_mode_branch::RULE,
    &test_only_export::RULE,
    &front::local::unprecedented_bugs::TEST_ORDER_STATE_LEAK,
    &front::local::pack_tests::TEST_RETURN_AND_DONE_ANTIPATTERN,
    &test_without_assertion::RULE,
    &front::local::then_chain::RULE,
    &front::local::then_truthiness::RULE,
    &proofs::THENABLE_SLOT_RELEASE,
    &front::typecheck::THROW_NON_ERROR,
    &front::local::time_in_test::RULE,
    &flow_taint::TIMING_UNSAFE_SECRET_COMPARE,
    &toctou_across_await::RULE,
    &front::local::todo_without_link::RULE,
    &front::local::too_many_positional::RULE,
    &transaction::RULE,
    &front::local::trivial_test::RULE,
    &front::local::pack_text::TROJAN_BIDI_OR_INVISIBLE_CHAR,
    &front::local::try_named_throws::RULE,
    &front::local::ts_ignore::RULE,
    &front::local::type_assertion::RULE,
    &pack_modules::TYPE_ONLY_IMPORT_EXPORT_LEAK,
    &type_widening_regression::RULE,
    &flow_value::UNASSIGNED_VARIABLE_READ,
    &front::local::unawaited_async_assertion::RULE,
    &front::typecheck::UNAWAITED_RETURN_IN_TRY,
    &front::typecheck::UNBOUND_METHOD,
    &front::local::pack_modules::UNBOUND_THIS_IN_FUNCTION,
    &front::local::unbounded_concurrency::RULE,
    &flow_protocol::UNBOUNDED_RETENTION_CHAIN,
    &front::local::mined_rules::UNBOUNDED_STREAM_BUFFER,
    &front::local::unchecked_cast_helper::RULE,
    &flow_protocol::UNCHECKED_FETCH_STATUS,
    &flow_value::UNCHECKED_INDEX_DEREF,
    &front::typecheck::UNCHECKED_REJECTION_PARAMETER,
    &uncleaned_resource::RULE,
    &front::local::uncleared_interval::RULE,
    &flow_value::UNCONDITIONAL_RECURSION,
    &pack_modules::UNDECLARED_PACKAGE_DEPENDENCY,
    &front::local::pack_bindings::UNDECLARED_VARIABLE,
    &constant_dial::RULE,
    &flow_taint::UNESCAPED_TEMPLATE_CONTEXT,
    &front::local::pack_bindings::UNEXPECTED_MULTILINE_CALL,
    &flow_protocol::UNHANDLED_NODE_CALLBACK_ERROR,
    &unit_mismatch::RULE,
    &front::local::unload_listener::RULE,
    &flow_value::UNMODIFIED_LOOP_CONDITION,
    &front::typecheck::UNNECESSARY_CONDITION,
    &unnecessary_export_hop::RULE,
    &front::typecheck::UNNECESSARY_QUALIFIER,
    &front::typecheck::UNNECESSARY_TEMPLATE_EXPRESSION,
    &front::typecheck::UNNECESSARY_TYPE_ARGUMENTS,
    &front::typecheck::UNNECESSARY_TYPE_ASSERTION,
    &front::typecheck::UNNECESSARY_TYPE_CONVERSION,
    &crate::plan::registry_contract::RULE,
    &unpassed_prop::RULE,
    &front::local::wave3_bugs::UNQUOTED_JSON_TEMPLATE_INTERPOLATION,
    &front::local::unreachable_code::RULE,
    &proofs::UNREAD_RESPONSE_BODY_LEAK,
    &front::local::unreasoned_disable::RULE,
    &front::local::unreleased_reader::RULE,
    &unresolved_import::RULE,
    &front::typecheck::UNSAFE_ANY_LEAK,
    &front::typecheck::UNSAFE_ARGUMENT,
    &front::local::pack_modules::UNSAFE_DECLARATION_MERGING,
    &flow_taint::UNSAFE_DYNAMIC_REGEXP,
    &front::typecheck::UNSAFE_ENUM_ASSIGNMENT,
    &front::typecheck::UNSAFE_ENUM_COMPARISON,
    &front::local::unsafe_html_sink::RULE,
    &front::local::pack_text::UNSAFE_IFRAME_SANDBOX,
    &front::local::unsafe_negation::RULE,
    &front::local::pack_operators::UNSAFE_OPTIONAL_CHAINING,
    &front::typecheck::UNSAFE_TEMPLATE_VALUE,
    &front::typecheck::UNSAFE_TYPE_ASSERTION,
    &front::typecheck::UNSAFE_UNARY_MINUS,
    &flow_protocol::UNSETTLED_PROMISE,
    &front::typecheck::UNSORTED_ARRAY_SORT,
    &flow_react::UNSTABLE_DEP_EFFECT_LOOP,
    &front::local::pack_react::UNSTABLE_MEMO_OR_CONTEXT_PROP,
    &front::local::pack_react::UNSTABLE_NESTED_COMPONENT,
    &front::local::unstable_store_args::RULE,
    &front::local::unthrowing_try::RULE,
    &front::local::unused_binding::RULE,
    &unused_export::RULE,
    &front::local::pack_operators::UNUSED_EXPRESSION_STATEMENT,
    &unused_file::RULE,
    &front::local::pack_bindings::UNUSED_OR_SHADOWED_LABEL,
    &front::local::unused_parameter::RULE,
    &front::local::pack_modules::UNUSED_PRIVATE_CLASS_MEMBER,
    &unused_result::RULE,
    &suppression::UNUSED,
    &front::local::unvalidated_parse::RULE,
    &flow_taint::UNVALIDATED_POSTMESSAGE_ORIGIN,
    &flow_taint::URL_AUTHORITY_INJECTION,
    &front::local::mined_rules::URL_CREDENTIAL_LEAK_IN_LOG,
    &front::local::unprecedented_bugs::URL_DOT_SEGMENT_ROUTE_COLLAPSE,
    &front::local::wave3_bugs::URL_EXTENSION_CHECK_WITH_QUERY,
    &flow_protocol::USE_AFTER_CLOSE,
    &front::typecheck::USELESS_DEFAULT_ASSIGNMENT,
    &proofs::UTF8_CHUNK_BOUNDARY_CORRUPTION,
    &front::local::vague_error_message::RULE,
    &proofs::VALUED_BRANCH_PRUNING,
    &front::local::pack_bindings::VAR_CLOSURE_IN_LOOP,
    &front::local::variable_shadowing::RULE,
    &front::local::pack_react::VOID_DOM_ELEMENT_WITH_CHILDREN,
    &front::local::wall_clock_assertion::RULE,
    &front::local::weak_assertions::RULE,
    &front::local::weak_boundary_type::RULE,
    &flow_taint::WEAK_CRYPTO,
    &front::local::pillar2_bugs::WINDOWS_DRIVE_OR_SEP_SLICE,
    &wire_identity::RULE,
    &front::local::workaround_without_link::RULE,
    &front::local::wrapper_registry::RULE,
    &write_only_field::RULE,
    &front::local::zombie_branch::RULE,
];

/// A production function of the head and the base function it continues.
struct Continued<'p> {
    path: &'p RepoPath,
    function: &'p Function,
    id: FunctionId,
    base_path: &'p RepoPath,
    before: &'p Function,
    base_id: FunctionId,
}

/// Each production function of the head that continues one of the base, in head order.
fn same_functions<'p>(places: &Correspondence<'p>) -> Vec<Continued<'p>> {
    let (head, base) = (places.after(), places.before());
    let source = |program: &Program, id: FunctionId| program.files[program.calls.functions[id].0].kind == FileKind::Source;
    let mut out: Vec<Continued> = places
        .functions()
        .filter(|&(base_id, id)| source(head, id) && source(base, base_id))
        .map(|(base_id, id)| Continued {
            path: head.function_path(id),
            function: head.function(id),
            id,
            base_path: base.function_path(base_id),
            before: base.function(base_id),
            base_id,
        })
        .collect();
    out.sort_by_key(|c| c.id);
    out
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
    use super::{Lane, Profile, RULES, RepoPath, Run};
    use crate::config::{Filters, Policy};
    use crate::finding::RuleId;
    use crate::front::local::Pack;
    use crate::snapshot::Snapshot;

    #[test]
    fn every_registered_check_runs_by_default_in_its_profile() {
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&Snapshot::from_texts(&[]), &filters).unwrap();
        let path = RepoPath::new("src/main.ts");
        let mut type_checks = std::collections::BTreeMap::new();
        for rule in RULES {
            let id = RuleId::of(rule);
            for profile in [Profile::App, Profile::Library] {
                let expected = rule.profile.is_none_or(|p| p == profile).then_some(rule.priority);
                assert_eq!(policy.priority(id, &path, profile), expected, "{id} in {profile:?}");
            }
            let input = match rule.run {
                Run::Local(_) | Run::LocalAndMarkdown(..) | Run::Markdown(_) => "syntax",
                Run::Pack(pack) => {
                    assert!(Pack::ALL.contains(&pack), "{id} is in an unscheduled pack");
                    "syntax"
                }
                Run::Program(_) | Run::LocalAndProgram(..) | Run::Findings(_) => "program",
                Run::TypeAware(names) => {
                    assert!(!names.is_empty(), "{id} has no checker");
                    for name in names {
                        assert_eq!(type_checks.insert(name, id), None, "{id} shares {name}");
                    }
                    "type"
                }
                Run::Delta(_) => "delta",
                Run::Core => "pipeline",
            };
            let scope = match rule.lane {
                Lane::Shape => "refactor",
                Lane::Local => "local",
            };
            println!("{id}\t{input}\t{scope}");
        }
    }

    #[test]
    fn ids_are_sorted_unique_kebab_case() {
        for pair in RULES.windows(2) {
            assert!(pair[0].id < pair[1].id, "{} must sort before {}", pair[0].id, pair[1].id);
        }
        for rule in RULES {
            assert!(
                rule.id.split('-').all(|w| !w.is_empty() && w.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())),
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
    fn published_rule_counts_match_the_registry() {
        let readme = include_str!("../../README.md");
        assert!(readme.contains(&format!("[{} rules](docs/rules.md)", RULES.len())));
        let catalog = include_str!("../../docs/rules.md");
        assert!(catalog.contains(&format!("all {} rules", RULES.len())));
        let mut counted = std::collections::BTreeMap::new();
        for line in catalog.lines() {
            let mut cells = line.split('|').map(str::trim).skip(1);
            let (Some(category), Some(Ok(count))) = (cells.next(), cells.next().map(str::parse::<usize>)) else { continue };
            counted.insert(category, count);
        }
        let mut actual = std::collections::BTreeMap::new();
        for rule in RULES {
            *actual.entry(rule.category.as_str()).or_insert(0) += 1;
        }
        assert_eq!(counted, actual, "docs/rules.md's rule count per category");
    }
}
