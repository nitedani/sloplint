//! The type-aware rules: one snapshot type-checked in process by tsrs, a Rust port of TypeScript 7.1.
//!
//! Lint and Oracle share the project loader and the same snapshot filesystem. Only owned
//! diagnostics and type evidence survive a checker's project.

pub use super::extract::exposed_types;
use super::local::LineIndex;
use super::oracle::projects::{Answers, Batch, Request, Saved, with_projects_ignoring};
use super::{fingerprint, narrowing};
use crate::config::Policy;
use crate::finding::{Finding, MODULE_ANCHOR, RuleId, TraceStep, Witness};
use crate::flow::promises::{self, Consumption, Rejection};
use crate::markdown;
use crate::model::{Effects, ExportSource, FileId, FileKind, Program, RepoPath, Resolution, Trust};
use crate::rules::{Category, Lane, Priority, RULES, Rule, Run};
use crate::snapshot::Snapshot;
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, ArrowFunctionBody, BinaryOperator, CallExpression, Expression, Statement};
use oxc_parser::Parser;
use oxc_semantic::{AstNode, NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use tsrs_compiler::Context;
use tsrs_core::json::{JsonMap, Value};
use tsrs_lint::engine::Options;
use tsrs_lint::payload::ConfiguredRule;
use tsrs_lint::protocol::{Diagnostic as Frame, Range, RuleMessage};
use tsrs_lint::rule::{RuleContext, visit_lint_nodes};

macro_rules! type_rule {
    ($name:ident, $id:literal, [$($tsrs:literal),+], $priority:ident, $category:ident, $lane:ident, $summary:literal, $help:literal $(, shadows: $shadows:expr)?) => {
        pub static $name: Rule = Rule {
            id: $id,
            summary: $summary,
            help: $help,
            profile: None,
            priority: Priority::$priority,
            category: Category::$category,
            lane: Lane::$lane,
            shadows: type_rule!(@shadows $($shadows)?),
            suppressible: true,
            max: None,
            run: Run::TypeAware(&[$($tsrs),+]),
            rewitness: None,
        };
    };
    (@shadows) => { &[] };
    (@shadows $shadows:expr) => { $shadows };
}

type_rule!(
    ARRAY_DELETE,
    "array-delete",
    ["no-array-delete"],
    P1,
    Correctness,
    Local,
    "`delete` on an array element, which leaves a hole and keeps the length",
    "use `splice` to remove the element, or assign `undefined` if the index must stay"
);

type_rule!(
    ASYNC_WITHOUT_AWAIT,
    "async-without-await",
    ["require-await"],
    P3,
    Async,
    Local,
    "An `async` function with no `await`, which turns its throws into rejections for nothing",
    "remove `async`, or await what it was meant to wait for"
);

type_rule!(
    AWAIT_NON_PROMISE,
    "await-non-promise",
    ["await-thenable"],
    P3,
    Async,
    Local,
    "`await` on a value whose type is not Promise-like",
    "drop the `await`, or await the promise the value was meant to be"
);

type_rule!(
    CONFUSING_VOID_EXPRESSION,
    "confusing-void-expression",
    ["no-confusing-void-expression"],
    P4,
    Types,
    Local,
    "The result of a call that returns nothing, used as a value",
    "call it as a statement; arrow shorthand such as `() => log(x)` is fine"
);

type_rule!(
    DEPRECATED_USE,
    "deprecated-use",
    ["no-deprecated"],
    P3,
    Contracts,
    Local,
    "A use of something marked `@deprecated`",
    "use what the deprecation notice names instead"
);

type_rule!(
    DUPLICATE_TYPE_CONSTITUENT,
    "duplicate-type-constituent",
    ["no-duplicate-type-constituents"],
    P4,
    Types,
    Local,
    "A union or intersection that repeats a member",
    "remove the repeated member"
);

type_rule!(
    EXHAUSTIVE_UNION,
    "exhaustive-union",
    ["switch-exhaustiveness-check"],
    P2,
    Types,
    Local,
    "A `switch` on a union or enum that misses some of its members",
    "add a `case` for each missing member, or a `default` that asserts `never`"
);

type_rule!(
    FILTER_FIRST,
    "filter-first",
    ["prefer-find"],
    P4,
    Readability,
    Local,
    "`.filter(..)[0]` to find one element",
    "use `.find(..)`"
);

type_rule!(
    FLOATING_PROMISE,
    "floating-promise",
    ["no-floating-promises"],
    P1,
    Async,
    Local,
    "A promise that is neither awaited, returned, voided nor caught",
    "await it, return it, or handle its rejection with `.catch`",
    shadows: &["ignored-pure-return"]
);

type_rule!(
    FOR_IN_ARRAY,
    "for-in-array",
    ["no-for-in-array"],
    P2,
    Correctness,
    Local,
    "`for..in` over an array, which walks string keys and inherited properties",
    "use `for..of`, or `.entries()` when the index matters"
);

type_rule!(
    GENERATED_EMPTY_OBJECT_TYPE,
    "generated-empty-object-type",
    ["no-generated-empty-object-type"],
    P3,
    Types,
    Local,
    "A type that resolves to `{}`, which accepts any value but `null` and `undefined`",
    "write the type you mean, or `object` or `unknown`"
);

type_rule!(
    IMPLIED_EVAL,
    "implied-eval",
    ["no-implied-eval"],
    P1,
    Correctness,
    Local,
    "A string of code run by `setTimeout`, `setInterval` or `new Function`",
    "pass a function instead of a string of code"
);

type_rule!(
    INCOMPATIBLE_ACCESSORS,
    "incompatible-accessors",
    ["related-getter-setter-pairs"],
    P3,
    Types,
    Local,
    "A getter whose type its setter does not accept, so `x.a = x.a` fails",
    "make the getter's type assignable to the setter's parameter"
);

type_rule!(
    INCONSISTENT_RETURN,
    "inconsistent-return",
    ["consistent-return"],
    P2,
    Correctness,
    Local,
    "A function that returns a value on some paths and nothing on others",
    "return a value on every path, or say `undefined` explicitly"
);

type_rule!(
    INDEX_MEMBERSHIP,
    "index-membership",
    ["prefer-includes"],
    P4,
    Readability,
    Local,
    "`indexOf(x) !== -1` to test membership",
    "use `.includes(x)`"
);

type_rule!(
    MANUAL_STARTS_ENDS_WITH,
    "manual-starts-ends-with",
    ["prefer-string-starts-ends-with"],
    P4,
    Readability,
    Local,
    "A prefix or suffix check written with indexes, `slice` or a regular expression",
    "use `startsWith` or `endsWith`"
);

type_rule!(
    MEANINGLESS_VOID,
    "meaningless-void",
    ["no-meaningless-void-operator"],
    P4,
    Readability,
    Local,
    "`void` on a call that already returns nothing",
    "remove the `void`"
);

type_rule!(
    MISUSED_PROMISE,
    "misused-promise",
    ["no-misused-promises"],
    P1,
    Async,
    Local,
    "A promise used as a condition, or an async function where a void callback is expected",
    "await the promise first, or wrap the async callback so its rejection is handled"
);

type_rule!(
    MISUSED_SPREAD,
    "misused-spread",
    ["no-misused-spread"],
    P1,
    Correctness,
    Local,
    "A spread into an object that loses what the value is: a promise, `Map`, function, array or class instance",
    "spread the fields you mean, or convert the value first, such as `Object.fromEntries(map)`",
    shadows: &["misused-promise"]
);

type_rule!(
    MIXED_ENUM,
    "mixed-enum",
    ["no-mixed-enums"],
    P3,
    Types,
    Local,
    "An enum with both number and string members",
    "give every member the same kind of value"
);

type_rule!(
    MIXED_PLUS_OPERANDS,
    "mixed-plus-operands",
    ["restrict-plus-operands"],
    P1,
    Correctness,
    Local,
    "`+` on operands that do not add up: an object, a symbol, or a number and a bigint",
    "convert both sides to the same type first"
);

type_rule!(
    MUTABLE_PRIVATE_FIELD,
    "mutable-private-field",
    ["prefer-readonly"],
    P4,
    Types,
    Local,
    "A private field written only where it is declared or in the constructor, but not `readonly`",
    "mark it `readonly`"
);

type_rule!(
    NON_INSTANCE_ASSIGNMENT,
    "non-instance-assignment",
    ["no-unsafe-class-instance-assignment"],
    P2,
    Types,
    Local,
    "A plain object assigned where a class instance is expected, so `instanceof` and private fields fail",
    "construct the class, or type the target as an interface"
);

type_rule!(
    NULLISH_DEFAULT_OPPORTUNITY,
    "nullish-default-opportunity",
    ["prefer-nullish-coalescing"],
    P4,
    Readability,
    Local,
    "`a || b` or `a ? a : b` for a default, which also replaces `0`, `''` and `false`",
    "use `a ?? b`"
);

type_rule!(
    OBJECT_TO_STRING,
    "object-to-string",
    ["no-base-to-string"],
    P2,
    Correctness,
    Local,
    "An object without its own `toString()` turned into a string: `[object Object]`",
    "format the fields you mean, or give the type a `toString()`",
    shadows: &["unsafe-template-value"]
);

type_rule!(
    OPTIONAL_CHAIN_OPPORTUNITY,
    "optional-chain-opportunity",
    ["prefer-optional-chain"],
    P4,
    Readability,
    Local,
    "`a && a.b && a.b.c`: a chain of guards that `?.` says in one",
    "use `a?.b?.c`"
);

type_rule!(
    REDUCE_INITIALIZER_CAST,
    "reduce-initializer-cast",
    ["prefer-reduce-type-parameter"],
    P4,
    Types,
    Local,
    "`reduce(.., [] as T[])`: a cast on the initial value to type the accumulator",
    "pass the type as `reduce<T[]>(.., [])`",
    shadows: &["type-assertion"]
);

type_rule!(
    REDUNDANT_BOOLEAN_COMPARISON,
    "redundant-boolean-comparison",
    ["no-unnecessary-boolean-literal-compare"],
    P4,
    Readability,
    Local,
    "A boolean compared with `true` or `false`",
    "use the boolean itself, or `!` it"
);

type_rule!(
    REDUNDANT_TYPE_CONSTITUENT,
    "redundant-type-constituent",
    ["no-redundant-type-constituents"],
    P3,
    Types,
    Local,
    "A union or intersection member that another member already overrides: `string | any`, `unknown & T`",
    "remove the member that has no effect"
);

type_rule!(
    REJECT_NON_ERROR,
    "reject-non-error",
    ["prefer-promise-reject-errors"],
    P2,
    Errors,
    Local,
    "A promise rejected with a value that is not an `Error`, so it carries no stack",
    "reject with an `Error`, or a subclass of it"
);

type_rule!(
    RETURN_THIS_TYPE,
    "return-this-type",
    ["prefer-return-this-type"],
    P4,
    Types,
    Local,
    "A method that returns `this` typed as its class, which a subclass then loses",
    "type the return as `this`"
);

type_rule!(
    SINGLE_USE_TYPE_PARAMETER,
    "single-use-type-parameter",
    ["no-unnecessary-type-parameters"],
    P3,
    Types,
    Local,
    "A type parameter used once, which relates nothing and hides a cast",
    "replace it with its constraint, or with `unknown`"
);

type_rule!(
    THROW_NON_ERROR,
    "throw-non-error",
    ["only-throw-error"],
    P3,
    Errors,
    Local,
    "Throwing a value that is not an `Error`, so it carries no stack",
    "throw an `Error`, or a subclass of it"
);

type_rule!(
    UNAWAITED_RETURN_IN_TRY,
    "unawaited-return-in-try",
    ["return-await"],
    P1,
    Async,
    Local,
    "A promise returned without `await` inside `try`, so its rejection skips the `catch` and `finally` runs too early",
    "write `return await` inside the `try`"
);

type_rule!(
    UNBOUND_METHOD,
    "unbound-method",
    ["unbound-method"],
    P2,
    Correctness,
    Local,
    "A class method that uses `this`, taken off its object without binding it",
    "call it as a method, bind it, or make it an arrow function property"
);

type_rule!(
    UNCHECKED_REJECTION_PARAMETER,
    "unchecked-rejection-parameter",
    ["use-unknown-in-catch-callback-variable"],
    P3,
    Errors,
    Local,
    "A `.catch` or rejection callback whose parameter is not typed `unknown`, though anything can be thrown",
    "type the parameter `unknown` and narrow it"
);

type_rule!(
    UNNECESSARY_CONDITION,
    "unnecessary-condition",
    ["no-unnecessary-condition"],
    P3,
    Types,
    Local,
    "A condition, `?.` or `??` that the types prove is always the same",
    "remove the check, or fix the type that says it cannot happen"
);

type_rule!(
    UNNECESSARY_QUALIFIER,
    "unnecessary-qualifier",
    ["no-unnecessary-qualifier"],
    P4,
    Readability,
    Local,
    "A namespace or enum qualifier inside that same namespace or enum",
    "remove the qualifier"
);

type_rule!(
    UNNECESSARY_TEMPLATE_EXPRESSION,
    "unnecessary-template-expression",
    ["no-unnecessary-template-expression"],
    P4,
    Readability,
    Local,
    "A template literal that only wraps a string: `${name}`",
    "use the value itself"
);

type_rule!(
    UNNECESSARY_TYPE_ARGUMENTS,
    "unnecessary-type-arguments",
    ["no-unnecessary-type-arguments"],
    P4,
    Types,
    Local,
    "A type argument equal to the parameter's default",
    "remove the type argument"
);

type_rule!(
    UNNECESSARY_TYPE_ASSERTION,
    "unnecessary-type-assertion",
    ["no-unnecessary-type-assertion"],
    P4,
    Types,
    Local,
    "An `as T` or `!` that does not change the expression's type",
    "remove the assertion"
);

type_rule!(
    UNNECESSARY_TYPE_CONVERSION,
    "unnecessary-type-conversion",
    ["no-unnecessary-type-conversion"],
    P3,
    Types,
    Local,
    "A conversion to the type the value already has: `String(str)`, `!!bool`, `+num`",
    "remove the conversion"
);

type_rule!(
    UNSAFE_ANY_LEAK,
    "unsafe-any-leak",
    ["no-unsafe-assignment", "no-unsafe-call", "no-unsafe-member-access", "no-unsafe-return"],
    P2,
    Types,
    Local,
    "An `any` assigned, called, read from or returned, so type checking stops there",
    "narrow the value from `unknown` with a check, or type its source"
);

type_rule!(
    UNSAFE_ARGUMENT,
    "unsafe-argument",
    ["no-unsafe-argument"],
    P2,
    Types,
    Local,
    "An `any` passed as an argument to a typed parameter",
    "narrow the value before passing it, or type its source"
);

type_rule!(
    UNSAFE_ENUM_ASSIGNMENT,
    "unsafe-enum-assignment",
    ["no-unsafe-enum-assignment"],
    P3,
    Types,
    Local,
    "A raw value or another enum's member assigned where an enum is expected",
    "assign a member of the expected enum"
);

type_rule!(
    UNSAFE_ENUM_COMPARISON,
    "unsafe-enum-comparison",
    ["no-unsafe-enum-comparison"],
    P2,
    Types,
    Local,
    "An enum compared with a raw value or with another enum",
    "compare it with a member of the same enum"
);

type_rule!(
    UNSAFE_TEMPLATE_VALUE,
    "unsafe-template-value",
    ["restrict-template-expressions"],
    P2,
    Correctness,
    Local,
    "An object, array or symbol in a template literal, which prints `[object Object]` or throws",
    "format the fields you mean, or convert the value with `String(..)` on purpose"
);

type_rule!(
    UNSAFE_TYPE_ASSERTION,
    "unsafe-type-assertion",
    ["no-unsafe-type-assertion"],
    P2,
    Types,
    Local,
    "An `as T` that narrows a value to a type the checker cannot prove it has",
    "narrow it with a check, or type the source",
    shadows: &["type-assertion"]
);

type_rule!(
    UNSAFE_UNARY_MINUS,
    "unsafe-unary-minus",
    ["no-unsafe-unary-minus"],
    P1,
    Correctness,
    Local,
    "`-x` on a value that is not a number or a bigint, which gives `NaN`",
    "convert the value to a number first, or fix its type"
);

type_rule!(
    UNSORTED_ARRAY_SORT,
    "unsorted-array-sort",
    ["require-array-sort-compare"],
    P2,
    Correctness,
    Local,
    "`.sort()` without a comparator on an array that is not of strings, which sorts numbers as text",
    "pass a comparator such as `(a, b) => a - b`"
);

type_rule!(
    USELESS_DEFAULT_ASSIGNMENT,
    "useless-default-assignment",
    ["no-useless-default-assignment"],
    P2,
    Types,
    Local,
    "A default for a value the types say is never `undefined`: a fallback for a case that cannot happen",
    "remove the default, or make the type say the value can be missing"
);

/// The repository root for a snapshot built in memory, which has no directory of its own.
const VIRTUAL_ROOT: &str = "/repo";

/// What a file no `tsconfig.json` above it governs is checked with; `noUncheckedIndexedAccess` keeps
/// a bounds check such as `if (items[0] === undefined)` from reading as an unnecessary condition.
const DEFAULT_OPTIONS: &str = r#"{"strict":true,"noUncheckedIndexedAccess":true,"target":"ESNext","module":"ESNext","moduleResolution":"bundler","jsx":"preserve","noEmit":true}"#;

/// Persistent pool of deep-stack threads for concurrent `tsrs` project checks.
static CHECKER_POOL: std::sync::OnceLock<rayon::ThreadPool> = std::sync::OnceLock::new();
static CHECKER_FAST: std::sync::Once = std::sync::Once::new();

/// The checker's codes for a type it cannot find: a module, a package's types, a global, JSX.
const MISSING_TYPES: &[&str] =
    &["TS2304", "TS2305", "TS2307", "TS2503", "TS2580", "TS2582", "TS2591", "TS2593", "TS2688", "TS2724", "TS2792", "TS7016", "TS7026"];

/// The rules that would report every parameter of a JavaScript file, where each one is `any`
/// or untyped collections widen to `unknown`.
static NEED_ANNOTATIONS: [&Rule; 6] = [
    &UNSAFE_ANY_LEAK,
    &UNSAFE_ARGUMENT,
    &UNCHECKED_REJECTION_PARAMETER,
    &UNSORTED_ARRAY_SORT,
    &OBJECT_TO_STRING,
    &NULLISH_DEFAULT_OPPORTUNITY,
];

/// The rules a missing type misleads: the checker reads it as `any`, which these take at face value.
static NEED_EVERY_TYPE: [&Rule; 16] = [
    &DUPLICATE_TYPE_CONSTITUENT,
    &IMPLIED_EVAL,
    &INCONSISTENT_RETURN,
    &NON_INSTANCE_ASSIGNMENT,
    &NULLISH_DEFAULT_OPPORTUNITY,
    &OBJECT_TO_STRING,
    &REDUNDANT_TYPE_CONSTITUENT,
    &REJECT_NON_ERROR,
    &UNCHECKED_REJECTION_PARAMETER,
    &UNNECESSARY_TYPE_ASSERTION,
    &UNNECESSARY_TYPE_CONVERSION,
    &UNSAFE_ANY_LEAK,
    &UNSAFE_ARGUMENT,
    &UNSAFE_TEMPLATE_VALUE,
    &UNSAFE_TYPE_ASSERTION,
    &UNSORTED_ARRAY_SORT,
];

/// Prepare type-aware rules before opening a project. Only owned diagnostic
/// frames survive it. Flow-sensitive filtering waits for the solved summaries.
#[derive(Default)]
pub struct Checks {
    pub(super) files: Vec<FileId>,
    configs: BTreeMap<FileId, Vec<ConfiguredRule>>,
    saved: Vec<Arc<Saved>>,
}

pub(super) type TypeErrorCounts = BTreeMap<u32, usize>;
pub(super) type FileTypeErrors = BTreeMap<RepoPath, TypeErrorCounts>;
pub(super) type FrameSlots = Vec<Mutex<Result<Vec<Frame>, String>>>;

impl Checks {
    pub(super) fn schedule(program: &Program, policy: &Policy) -> Self {
        let all: Vec<FileId> = (0..program.files.len()).collect();
        Self::schedule_for(program, policy, &all)
    }

    pub(super) fn schedule_for(program: &Program, policy: &Policy, subset: &[FileId]) -> Self {
        let mut files = Vec::new();
        let mut configs = BTreeMap::new();
        for &id in subset {
            let Some(facts) = program.files.get(id) else { continue };
            if !facts.parsed {
                continue;
            }
            files.push(id);
            if facts.kind != FileKind::Source {
                continue;
            }
            let profile = program.profile(&facts.path);
            let mut rules = Vec::new();
            for rule in RULES {
                if let Run::TypeAware(names) = rule.run
                    && policy.priority(RuleId::of(rule), &facts.path, profile).is_some()
                {
                    rules.extend(names.iter().map(|name| ConfiguredRule { name: name.to_string(), options: options(name) }));
                }
            }
            if !rules.is_empty() {
                configs.insert(id, rules);
            }
        }
        if configs.is_empty() {
            files.clear();
        }
        Self { files, configs, saved: Vec::new() }
    }

    pub(super) fn rules_for_file(&self, file: FileId) -> Option<Vec<String>> {
        // options() is a pure function of the rule name.
        Some(self.configs.get(&file)?.iter().map(|r| r.name.clone()).collect())
    }

    pub(super) fn check_semantics(
        &self,
        project: &'static tsrs_compiler::Program,
        sources: &[(FileId, tsrs_core::P<tsrs_ast::SourceFile>)],
    ) -> (FrameSlots, Vec<Mutex<TypeErrorCounts>>) {
        project.bind_source_files();
        let list: Vec<_> = sources.iter().map(|&(_, source)| source).collect();
        let results: Vec<Mutex<Result<Vec<Frame>, String>>> = sources.iter().map(|_| Mutex::new(Ok(Vec::new()))).collect();
        let type_errors: Vec<Mutex<BTreeMap<u32, usize>>> = sources.iter().map(|_| Mutex::new(BTreeMap::new())).collect();
        // Check every source before visiting lint nodes. A rule asking about a type too early
        // could otherwise turn a file diagnostic into a global one with no location.
        let pooled = project.for_each_checker_group(&Context::default(), &list, |checker, index, file| {
            let diagnostics = project.get_semantic_diagnostics_with_checker(&Context::default(), checker, file);
            let mut output = results[index].lock().unwrap_or_else(|e| e.into_inner());
            let mut errs = type_errors[index].lock().unwrap_or_else(|e| e.into_inner());
            for diagnostic in diagnostics {
                if diagnostic.file() != Some(file) {
                    continue;
                }
                let code = diagnostic.code();
                if let Ok(code_u32) = u32::try_from(code) {
                    *errs.entry(code_u32).or_default() += 1;
                }
                let id = format!("TS{code}");
                if MISSING_TYPES.contains(&id.as_str()) {
                    output.as_mut().expect("checking precedes lint").push(Frame {
                        message: RuleMessage { id, ..Default::default() },
                        file_path: Some(file.file_name().to_owned()),
                        ..Default::default()
                    });
                }
            }
        });
        assert!(pooled, "a program tsrs_compiler creates has a checker pool");
        (results, type_errors)
    }

    pub(super) fn lint_source(
        &self,
        project: &'static tsrs_compiler::Program,
        checker: &mut tsrs_checker::Checker,
        file_id: FileId,
        file: tsrs_core::P<tsrs_ast::SourceFile>,
        output: &mut Result<Vec<Frame>, String>,
    ) {
        let diagnostics = output.as_mut().expect("one lint pass per source");
        if project.options().get_emit_declarations() {
            for diagnostic in project.get_declaration_diagnostics_with_checker(&Context::default(), checker, file) {
                let id = format!("TS{}", diagnostic.code());
                if diagnostic.file() == Some(file) && MISSING_TYPES.contains(&id.as_str()) {
                    diagnostics.push(Frame {
                        message: RuleMessage { id, ..Default::default() },
                        file_path: Some(file.file_name().to_owned()),
                        ..Default::default()
                    });
                }
            }
        }
        if let Some(configured) = self.configs.get(&file_id) {
            let mut context = RuleContext {
                source_file: file,
                program: project,
                checker,
                rule_name: "",
                options: Options { suppress_program_diagnostics: true, ..Default::default() },
                diagnostics,
            };
            if let Err(error) = lint(configured, &mut context) {
                *output = Err(error);
            }
        }
    }

    pub(super) fn collect(
        &self,
        program: &Program,
        project: &'static tsrs_compiler::Program,
        sources: &[(FileId, tsrs_core::P<tsrs_ast::SourceFile>)],
    ) -> Result<(Vec<Frame>, FileTypeErrors), String> {
        let (results, raw_errs) = self.check_semantics(project, sources);
        let list: Vec<_> = sources.iter().map(|&(_, source)| source).collect();
        project.for_each_checker_group(&Context::default(), &list, |checker, index, file| {
            let mut output = results[index].lock().unwrap_or_else(|e| e.into_inner());
            self.lint_source(project, checker, sources[index].0, file, &mut output);
        });
        let mut frames = Vec::new();
        for output in results {
            frames.extend(output.into_inner().unwrap_or_else(|e| e.into_inner())?);
        }
        let mut type_errors = BTreeMap::new();
        for (&(file_id, _), errs) in sources.iter().zip(raw_errs) {
            let map = errs.into_inner().unwrap_or_else(|e| e.into_inner());
            if !map.is_empty() {
                type_errors.insert(program.files[file_id].path.clone(), map);
            }
        }
        Ok((frames, type_errors))
    }

    pub(super) fn append(&mut self, batch: &Batch) {
        self.saved.extend(batch.saved().cloned());
    }

    #[cfg(test)]
    pub(super) fn separate(&mut self, program: &Program, previous: Option<&Batch>) -> Result<Batch, String> {
        let snapshot_files = sources(program);
        self.separate_files(program, self.files.clone(), snapshot_files, previous, true, None)
    }

    pub(super) fn separate_files(
        &mut self,
        program: &Program,
        files: Vec<FileId>,
        snapshot_files: Arc<BTreeMap<String, Arc<str>>>,
        previous: Option<&Batch>,
        disk_cache: bool,
        ignored_sources: Option<&BTreeSet<String>>,
    ) -> Result<Batch, String> {
        if files.is_empty() {
            return Ok(Batch::default());
        }
        let lint_set: BTreeSet<FileId> = files.iter().copied().collect();
        let request = Request {
            program,
            files,
            lint_only: true,
            disk_cache,
            checks: Some(self),
            lint_files: Some(&lint_set),
            queries: &BTreeMap::new(),
            snapshot_files,
        };
        let batch = with_projects_ignoring(request, previous, ignored_sources, |project, sources, _| {
            let mut answers = Answers::default();
            let (frames, type_errors) = self.collect(program, project, sources)?;
            answers.frames = frames;
            answers.type_errors = type_errors;
            Ok(answers)
        })?;
        self.append(&batch);
        Ok(batch)
    }

    pub fn finish(self, program: &Program) -> Result<Vec<Finding>, String> {
        if self.files.is_empty() {
            return Ok(vec![]);
        }
        findings_on(program, &program.snapshot, &root(program), self.saved, None)
    }

    pub(super) fn finish_fast(
        self,
        base: &Program,
        snapshot: &Snapshot,
        after_facts: &BTreeMap<FileId, &crate::model::FileFacts>,
    ) -> Result<Vec<Finding>, String> {
        if self.files.is_empty() {
            return Ok(vec![]);
        }
        findings_on(base, snapshot, &root(base), self.saved, Some(after_facts))
    }
}

/// Use the native tsrs rule registry without its command-line engine, which always falls
/// back to the host filesystem, even for files removed in this snapshot.
fn lint<'a>(configured: &'a [ConfiguredRule], context: &mut RuleContext<'a>) -> Result<(), String> {
    let mut rules = Vec::with_capacity(configured.len());
    for config in configured {
        let mut rule = tsrs_lint::registry::create_rule(config)?;
        context.rule_name = &config.name;
        rule.initialize(context);
        rules.push(rule);
    }
    let mut listeners = std::collections::HashMap::new();
    visit_lint_nodes(context.source_file, &mut |event, node| {
        let active = listeners
            .entry(event)
            .or_insert_with(|| rules.iter().enumerate().filter_map(|(i, rule)| rule.listens_to(event).then_some(i)).collect::<Vec<_>>());
        for &i in active.iter() {
            context.rule_name = &configured[i].name;
            rules[i].visit(event, node, context);
        }
    });
    Ok(())
}

/// Each tsrs rule's options, as its constructor reads them.
fn options(tsrs: &str) -> Value {
    let flags =
        |flags: &[(&str, bool)]| Value::Object(JsonMap::from_iter(flags.iter().map(|(name, on)| ((*name).into(), Value::Bool(*on)))));
    match tsrs {
        // `while (true)` is how a loop that ends inside says so.
        "no-unnecessary-condition" => {
            Value::Object(JsonMap::from_iter([("allowConstantLoopConditions".into(), Value::String("only-allowed-literals".into()))]))
        }
        // Only a return whose rejection would skip a `catch` or outlive a `finally`.
        "return-await" => Value::String("error-handling-correctness-only".into()),
        "no-confusing-void-expression" => {
            flags(&[("ignoreArrowShorthand", true), ("ignoreVoidOperator", true), ("ignoreVoidReturningFunctions", true)])
        }
        // `[...text]` splits a string into code points on purpose.
        "no-misused-spread" => Value::Object(JsonMap::from_iter([("allow".into(), Value::Array(vec![Value::String("string".into())]))])),
        "switch-exhaustiveness-check" => flags(&[("considerDefaultExhaustiveForUnions", true)]),
        "unbound-method" => flags(&[("ignoreStatic", true)]),
        "prefer-nullish-coalescing" => flags(&[("ignoreConditionalTests", true)]),
        _ => Value::Null,
    }
}

/// The snapshot, including in-tree symlinks, sharing `Arc<str>` buffers directly.
pub(super) fn sources(program: &Program) -> std::sync::Arc<BTreeMap<String, std::sync::Arc<str>>> {
    sources_from(&program.snapshot)
}

pub(super) fn sources_from(snapshot: &Snapshot) -> std::sync::Arc<BTreeMap<String, std::sync::Arc<str>>> {
    let mut files: BTreeMap<String, std::sync::Arc<str>> = snapshot
        .texts()
        .filter(|(path, _)| !markdown::is_doc(path))
        .map(|(path, text)| (path.as_str().to_owned(), std::sync::Arc::clone(text)))
        .collect();
    for (link, target) in snapshot.links() {
        if let Some(text) = snapshot.text(target) {
            files.insert(link.as_str().to_owned(), std::sync::Arc::clone(text));
        }
    }
    std::sync::Arc::new(files)
}

/// TypeScript files no `tsconfig.json` above them governs.
pub(super) fn unconfigured_ts(program: &Program) -> Vec<&RepoPath> {
    let configs: Vec<&str> = program
        .snapshot
        .paths()
        .iter()
        .filter(|p| p.file_name() == "tsconfig.json")
        .map(|p| p.as_str().strip_suffix("tsconfig.json").expect("the file name").trim_end_matches('/'))
        .collect();
    program
        .snapshot
        .texts()
        .map(|(path, _)| path)
        .filter(|path| {
            [".ts", ".tsx", ".mts", ".cts"].iter().any(|ext| path.as_str().ends_with(ext)) && !configs.iter().any(|dir| path.is_under(dir))
        })
        .collect()
}

/// A strict root config that lists the TypeScript files no `tsconfig.json` above them governs, so
/// nothing else on disk joins them; `None` when every file has a config.
pub(super) fn default_tsconfig(program: &Program) -> Option<String> {
    let files: Vec<&str> = unconfigured_ts(program).into_iter().map(RepoPath::as_str).collect();
    (!files.is_empty()).then(|| {
        format!(r#"{{"compilerOptions":{DEFAULT_OPTIONS},"files":{}}}"#, serde_json::to_string(&files).expect("strings serialize"))
    })
}

/// Where the snapshot's files are, as tsrs reads them.
pub(super) fn root(program: &Program) -> String {
    match program.snapshot.root.as_deref().and_then(|r| r.to_str()) {
        Some(root) => root.replace('\\', "/").trim_end_matches('/').to_string(),
        None => VIRTUAL_ROOT.to_string(),
    }
}

fn checker_pool() -> &'static rayon::ThreadPool {
    CHECKER_FAST.call_once(|| tsrs_core::fast::set_enabled(true));
    CHECKER_POOL.get_or_init(|| {
        let threads = std::env::var("RAYON_NUM_THREADS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(2, std::num::NonZero::get).clamp(2, 32));
        rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .stack_size(128 << 20)
            .thread_name(|i| format!("slopzero-typecheck-{i}"))
            .build()
            .expect("create typecheck thread pool")
    })
}

/// Runs `work` on the deep-stack checker pool so concurrent trials and TS projects run in parallel.
pub(super) fn on_checker_thread<T: Send>(work: impl FnOnce() -> T + Send) -> Result<T, String> {
    Ok(checker_pool().install(work))
}

/// What a rule says when it cannot judge a file whose config leaves `strictNullChecks` off, where
/// every type may hold `null`: none of its findings there are trusted.
const NO_STRICT_NULL_CHECKS: &str = "noStrictNullCheck";

/// Pre-filtered diagnostic cache for one `Saved` project so cached files without cross-file rules
/// skip Oxc re-parsing on incremental rebuilds.
pub(super) struct PreparedFrames {
    missing: Vec<RepoPath>,
    files: BTreeMap<RepoPath, PreparedFile>,
}

enum PreparedFile {
    Ready(Vec<(&'static Rule, Finding)>),
    NeedsProgram(Vec<(&'static Rule, usize)>),
}

enum FileWork<'a> {
    Cached(&'a [(&'static Rule, Finding)], usize),
    Recompute(Vec<(&'static Rule, &'a Frame)>),
}

fn needs_program(rule: &'static Rule, frame: &Frame) -> bool {
    std::ptr::eq(rule, &FILTER_FIRST)
        || std::ptr::eq(rule, &UNNECESSARY_CONDITION)
        || std::ptr::eq(rule, &DEPRECATED_USE)
        || std::ptr::eq(rule, &FLOATING_PROMISE)
        || std::ptr::eq(rule, &UNBOUND_METHOD)
        || (std::ptr::eq(rule, &MISUSED_PROMISE) && frame.message.id == "voidReturnArgument")
}

fn local_filter_drop(rule: &'static Rule, frame: &Frame, semantic: &Semantic, node: Option<NodeId>, range: Range) -> bool {
    (std::ptr::eq(rule, &INCONSISTENT_RETURN) && node.is_some_and(|n| returns_checked_elsewhere(semantic, n, &frame.message.id)))
        || (std::ptr::eq(rule, &ASYNC_WITHOUT_AWAIT) && node.is_some_and(|n| async_in_context(semantic, n)))
        || (std::ptr::eq(rule, &MIXED_PLUS_OPERANDS) && node.is_some_and(|n| never_runs(semantic, n)))
        || (std::ptr::eq(rule, &REJECT_NON_ERROR) && outermost_call(semantic, range).is_some_and(|c| rejects_caught(semantic, c)))
        || (std::ptr::eq(rule, &MISUSED_SPREAD) && node.is_some_and(|n| excluded_by_includes(semantic, n)))
        || (std::ptr::eq(rule, &UNSAFE_TYPE_ASSERTION) && node.is_some_and(|n| guarded_unknown_record_cast(semantic, n)))
        || (std::ptr::eq(rule, &CONFUSING_VOID_EXPRESSION) && node.is_some_and(|n| return_void_in_void_fn(semantic, n)))
}

fn build_finding(
    rule: &'static Rule,
    path: &RepoPath,
    lines: &LineIndex,
    semantic: &Semantic,
    node: Option<NodeId>,
    frame: &Frame,
    (message, trace): (String, Vec<TraceStep>),
) -> Finding {
    let range = frame.range.unwrap_or(Range { pos: 0, end: 0 });
    let (anchor, content) = match node {
        Some(node) => (fingerprint::anchor(semantic, node), fingerprint::content(semantic, node)),
        None => (MODULE_ANCHOR.to_string(), 0),
    };
    Finding {
        rule: RuleId::of(rule),
        path: path.clone(),
        span: lines.span(range.pos, range.end),
        anchor,
        content,
        measure: 1,
        message,
        witness: frame
            .labeled_ranges
            .iter()
            .map(|l| Witness { path: path.clone(), span: lines.span(l.range.pos, l.range.end), note: l.label.clone() })
            .collect(),
        evidence: Default::default(),
        trace,
    }
}

fn prepare_saved(frames: &[Frame], snapshot: &Snapshot, root: &str) -> PreparedFrames {
    let mut missing = BTreeSet::new();
    let mut by_file: BTreeMap<RepoPath, Vec<(&'static Rule, usize)>> = BTreeMap::new();
    for (index, frame) in frames.iter().enumerate() {
        let Some(path) = frame.file_path.as_deref().and_then(|p| p.strip_prefix(root)?.strip_prefix('/')) else { continue };
        match frame.rule.as_deref().and_then(slopzero_rule) {
            Some(rule) => by_file.entry(RepoPath::new(path)).or_default().push((rule, index)),
            None if MISSING_TYPES.contains(&frame.message.id.as_str()) => _ = missing.insert(RepoPath::new(path)),
            None => {}
        }
    }
    let entries: Vec<_> = by_file.into_iter().collect();
    let files: BTreeMap<RepoPath, PreparedFile> = entries
        .into_par_iter()
        .map(|(path, indices)| {
            let mut active = indices.clone();
            let blind: Vec<&Rule> =
                active.iter().filter(|(_, i)| frames[*i].message.id == NO_STRICT_NULL_CHECKS).map(|(rule, _)| *rule).collect();
            active.retain(|(rule, _)| !blind.iter().any(|r| std::ptr::eq(*r, *rule)));
            if SourceType::from_path(path.as_str()).is_ok_and(|t| t.is_javascript()) {
                active.retain(|(rule, _)| !NEED_ANNOTATIONS.iter().any(|r| std::ptr::eq(*r, *rule)));
            }
            if active.is_empty() {
                return (path, PreparedFile::Ready(Vec::new()));
            }
            if active.iter().any(|&(rule, i)| needs_program(rule, &frames[i])) {
                return (path, PreparedFile::NeedsProgram(indices));
            }
            let Some(text) = snapshot.text(&path) else {
                return (path, PreparedFile::Ready(Vec::new()));
            };
            let allocator = Allocator::default();
            let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
            let parsed = Parser::new(&allocator, text, source_type).parse();
            let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
            let lines = LineIndex::new(text);
            let mut out = Vec::with_capacity(active.len());
            for (rule, i) in active {
                let frame = &frames[i];
                let range = frame.range.unwrap_or(Range { pos: 0, end: 0 });
                let node = innermost(&semantic, range);
                if local_filter_drop(rule, frame, &semantic, node, range) {
                    continue;
                }
                let finding = build_finding(rule, &path, &lines, &semantic, node, frame, (frame.message.description.clone(), Vec::new()));
                out.push((rule, finding));
            }
            (path, PreparedFile::Ready(out))
        })
        .collect();
    PreparedFrames { missing: missing.into_iter().collect(), files }
}

fn collect_raw_frames<'a>(frames: &'a [Frame], root: &str, target: &RepoPath) -> Vec<(&'static Rule, &'a Frame)> {
    frames
        .iter()
        .filter_map(|frame| {
            let path = frame.file_path.as_deref().and_then(|p| p.strip_prefix(root)?.strip_prefix('/'))?;
            if path != target.as_str() {
                return None;
            }
            Some((slopzero_rule(frame.rule.as_deref()?)?, frame))
        })
        .collect()
}

fn filter_file(
    program: &Program,
    snapshot: &Snapshot,
    after_facts: Option<&BTreeMap<FileId, &crate::model::FileFacts>>,
    partial: &[bool],
    path: RepoPath,
    mut frames: Vec<(&'static Rule, &Frame)>,
) -> Vec<Finding> {
    let blind: Vec<&Rule> = frames.iter().filter(|(_, frame)| frame.message.id == NO_STRICT_NULL_CHECKS).map(|(rule, _)| *rule).collect();
    frames.retain(|(rule, _)| !blind.iter().any(|r| std::ptr::eq(*r, *rule)));
    let file = program.file(&path);
    if file.is_some_and(|file| partial[file]) {
        frames.retain(|(rule, _)| !NEED_EVERY_TYPE.iter().any(|r| std::ptr::eq(*r, *rule)));
    }
    if SourceType::from_path(path.as_str()).is_ok_and(|t| t.is_javascript()) {
        frames.retain(|(rule, _)| !NEED_ANNOTATIONS.iter().any(|r| std::ptr::eq(*r, *rule)));
    }
    if frames.is_empty() {
        return Vec::new();
    }
    let Some(text) = snapshot.text(&path) else { return Vec::new() };
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let mut findings = Vec::with_capacity(frames.len());
    for (rule, frame) in frames {
        let range = frame.range.unwrap_or(Range { pos: 0, end: 0 });
        if std::ptr::eq(rule, &FILTER_FIRST)
            && !file.is_some_and(|file| {
                let facts = after_facts.and_then(|m| m.get(&file).copied()).unwrap_or(&program.files[file]);
                facts
                    .rewrites
                    .get(&(range.pos, range.end))
                    .is_some_and(|pass| pass.usage == crate::model::ArrayUse::Find && crate::flow::arrays::equivalent(program, file, pass))
            })
        {
            continue;
        }
        let node = innermost(&semantic, range);
        if std::ptr::eq(rule, &UNNECESSARY_CONDITION)
            && node.is_some_and(|n| file.is_none_or(|file| narrowing::blind_spot(program, file, &semantic, n, &frame.message.id)))
        {
            continue;
        }
        if std::ptr::eq(rule, &DEPRECATED_USE) && node.is_some_and(|n| own_reexport(program, &path, &semantic, n)) {
            continue;
        }
        if std::ptr::eq(rule, &FLOATING_PROMISE)
            && outermost_call(&semantic, range).is_some_and(|c| returns_argument(c) || handled_by_callee(program, &path, &lines, c))
        {
            continue;
        }
        if std::ptr::eq(rule, &UNBOUND_METHOD) && node.is_some_and(|n| unbound_method_safe(program, &semantic, n)) {
            continue;
        }
        let callback = if std::ptr::eq(rule, &MISUSED_PROMISE) && frame.message.id == "voidReturnArgument" {
            node.and_then(|n| callback_result(program, &path, &lines, &semantic, n, range))
        } else {
            None
        };
        if matches!(callback, Some(CallbackResult::Safe)) {
            continue;
        }
        if local_filter_drop(rule, frame, &semantic, node, range) {
            continue;
        }
        let (message, trace) = if let Some(CallbackResult::Discarded(proof)) = callback {
            proof
        } else if std::ptr::eq(rule, &FLOATING_PROMISE) {
            (floating_message(&semantic, range, &frame.message.id), Vec::new())
        } else {
            (frame.message.description.clone(), Vec::new())
        };
        findings.push(build_finding(rule, &path, &lines, &semantic, node, frame, (message, trace)));
    }
    findings
}

/// Rule diagnostics as findings; the checker's own messages about the code's types are left to `tsc`.
fn findings_on(
    program: &Program,
    snapshot: &Snapshot,
    root: &str,
    saved: Vec<Arc<Saved>>,
    after_facts: Option<&BTreeMap<FileId, &crate::model::FileFacts>>,
) -> Result<Vec<Finding>, String> {
    saved.par_iter().for_each(|project| {
        project.prepared.get_or_init(|| prepare_saved(&project.answers.frames, snapshot, root));
    });
    let mut missing = BTreeSet::new();
    let mut by_file: BTreeMap<RepoPath, FileWork<'_>> = BTreeMap::new();
    for (project_idx, project) in saved.iter().enumerate() {
        let prepared = project.prepared.get().expect("initialized above");
        missing.extend(prepared.missing.iter().cloned());
        for (path, entry) in &prepared.files {
            match by_file.entry(path.clone()) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    let work = match entry {
                        PreparedFile::Ready(items) => FileWork::Cached(items, project_idx),
                        PreparedFile::NeedsProgram(indices) => {
                            let frames = indices.iter().map(|&(rule, i)| (rule, &project.answers.frames[i])).collect();
                            FileWork::Recompute(frames)
                        }
                    };
                    slot.insert(work);
                }
                std::collections::btree_map::Entry::Occupied(mut slot) => {
                    let extra = collect_raw_frames(&project.answers.frames, root, path);
                    match slot.get_mut() {
                        FileWork::Recompute(frames) => frames.extend(extra),
                        FileWork::Cached(_, first_idx) => {
                            let mut combined = collect_raw_frames(&saved[*first_idx].answers.frames, root, path);
                            combined.extend(extra);
                            *slot.get_mut() = FileWork::Recompute(combined);
                        }
                    }
                }
            }
        }
    }
    let partial = partially_typed(program, &missing);
    let entries: Vec<_> = by_file.into_iter().collect();
    let per_file: Vec<Vec<Finding>> = entries
        .into_par_iter()
        .map(|(path, work)| match work {
            FileWork::Cached(items, _) => {
                if snapshot.text(&path).is_none() {
                    return Vec::new();
                }
                let is_partial = program.file(&path).is_some_and(|file| partial[file]);
                items
                    .iter()
                    .filter(|(rule, _)| !is_partial || !NEED_EVERY_TYPE.iter().any(|r| std::ptr::eq(*r, *rule)))
                    .map(|(_, finding)| finding.clone())
                    .collect()
            }
            FileWork::Recompute(frames) => filter_file(program, snapshot, after_facts, &partial, path, frames),
        })
        .collect();
    Ok(per_file.into_iter().flatten().collect())
}

/// Why a promise nobody handles is a bug, naming the call that makes it when the call is short.
fn floating_message(semantic: &Semantic, range: Range, id: &str) -> String {
    let unhandled = "the error goes unhandled: Node's default is to crash the process, and a browser only logs it";
    if id.starts_with("floatingPromiseArray") {
        return format!(
            "these promises are neither awaited nor caught, so if one rejects, {unhandled}; `await Promise.all(..)` them, or mark a deliberate fire-and-forget with `void`"
        );
    }
    let callee = semantic.nodes().iter().find_map(|n| {
        let callee = match n.kind() {
            AstKind::CallExpression(c) => &c.callee,
            AstKind::NewExpression(c) => &c.callee,
            _ => return None,
        };
        let span = n.kind().span();
        (range.pos <= span.start && span.end <= range.end).then(|| callee.span().source_text(semantic.source_text()))
    });
    let promise = match callee.filter(|c| c.len() <= 40 && !c.contains('\n')) {
        Some(callee) => format!("the promise from `{callee}(..)`"),
        None => "this promise".to_string(),
    };
    format!(
        "{promise} is neither awaited nor caught, so if it rejects, {unhandled}; `await` it, add `.catch(..)`, or mark a deliberate fire-and-forget with `void`"
    )
}

/// Methods of `Object` that hand back the object they were given, so they make no promise of their own.
const RETURNS_ARGUMENT: &[&str] = &["defineProperty", "defineProperties", "assign", "freeze", "seal", "preventExtensions"];

/// The outermost call inside `range`.
fn outermost_call<'a>(semantic: &Semantic<'a>, range: Range) -> Option<&'a CallExpression<'a>> {
    semantic.nodes().iter().find_map(|n| match n.kind() {
        AstKind::CallExpression(c) if range.pos <= c.span.start && c.span.end <= range.end => Some(c),
        _ => None,
    })
}

/// `Object.defineProperty(query, …)`: the value is the thenable it was given, not a new promise.
fn returns_argument(call: &CallExpression) -> bool {
    matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
        if m.object.is_specific_id("Object") && RETURNS_ARGUMENT.contains(&m.property.name.as_str()))
}

/// A call to a sync function of this program that handles a promise it is passed and hands back what
/// it was given: `markHandled(promise)`. A promise it makes itself, or an async function's, is its own.
fn handled_by_callee(program: &Program, path: &RepoPath, lines: &LineIndex, call: &CallExpression) -> bool {
    let span = lines.span(call.span.start, call.span.end);
    let Some(caller) = program.function_at(path, span) else { return false };
    let Some(&(file, _)) = program.calls.functions.get(caller) else { return false };
    let calls = &program.function(caller).calls;
    let Some(index) = calls.iter().position(|c| c.span.start == span.start && c.span.end == span.end) else { return false };
    let facts = &program.files[file];
    let actuals = &calls[index].shapes;
    let answer = facts.oracle_types.get(&(span.start, span.end));
    let mut candidates = BTreeSet::new();
    if let Some(id) = program.calls.targets.get(caller).and_then(|t| t.get(index)).copied().flatten() {
        candidates.insert(id);
    }
    if let Some(answer) = answer {
        if answer.callee.is_none()
            && let Some(cx) = crate::flow::interp::Cx::new(program, &program.summaries, caller)
            && cx.body.ops.iter().zip(&cx.body.spans).any(|(op, at)| {
                matches!(op, crate::model::Op::Call { this: Some(receiver), .. }
                    if *at == span && *receiver < cx.body.this())
            })
            && (!program.frontier.closed.get(caller).copied().unwrap_or(false)
                || program.demand.callers.get(caller).is_none_or(Vec::is_empty))
        {
            // A public caller can receive an implementation from outside the project.
            return false;
        }
        candidates.extend(answer.callee_candidates.iter().filter_map(|&d| super::oracle::implementation(program, d)));
    }
    !candidates.is_empty() && candidates.into_iter().all(|id| handled_return(program, id, actuals, &mut BTreeSet::new()))
}

/// A handler follows the identity of the returned promise. Check every reachable return,
/// specializing branches only with literal arguments at this call site.
fn handled_return(program: &Program, callee: usize, actuals: &[crate::model::ArgShape], active: &mut BTreeSet<usize>) -> bool {
    if !active.insert(callee) {
        return false;
    }
    let handled = returns_observed(program, callee, actuals, active);
    active.remove(&callee);
    handled
}

fn returns_observed(program: &Program, callee: usize, actuals: &[crate::model::ArgShape], active: &mut BTreeSet<usize>) -> bool {
    use crate::model::{AllocKind, ArgShape, CalleeRef, Key, Op, Term, Test, TyTag};
    let Some(summary) = program.summaries.get(callee) else { return false };
    if program.calls.functions.get(callee).is_none() {
        return false;
    }
    let function = program.function(callee);
    if summary.trust != Trust::Exact {
        return false;
    }
    if function.is_async {
        return !summary.throws.may()
            && crate::flow::interp::Cx::new(program, &program.summaries, callee)
                .is_some_and(|cx| cx.body.blocks.iter().any(|b| b.unwind.is_some()));
    }
    if summary.effects.has(Effects::HANDLES_PROMISE.with(Effects::RETURNS_ARG)) {
        return true;
    }
    let Some(cx) = crate::flow::interp::Cx::new(program, &program.summaries, callee) else { return false };
    let body = cx.body;
    if body.opaque || body.order.is_empty() {
        return false;
    }
    let mut pending = vec![(0, BTreeSet::new())];
    let mut inputs = BTreeMap::<_, BTreeSet<_>>::new();
    while let Some((block, mut observed)) = pending.pop() {
        if let Some(before) = inputs.get(&block) {
            observed.retain(|l| before.contains(l));
            if before == &observed {
                continue;
            }
        }
        inputs.insert(block, observed.clone());
        let b = &body.blocks[block as usize];
        if let Some(handler) = b.unwind {
            pending.push((handler, BTreeSet::new()));
        }
        for (_, op) in body.block_ops(block) {
            if let Some(local) = op.defines() {
                observed.remove(&local);
            }
            if let Op::Copy { to, from } = op
                && observed.contains(from)
            {
                observed.insert(*to);
            }
            if let Op::Call { callee, this: Some(receiver), args, .. } = op {
                let name = match callee {
                    CalleeRef::Site(site) => function.calls[*site as usize].name.as_str(),
                    CalleeRef::Member { key } => cx.atom(*key),
                    _ => continue,
                };
                let callback = match name {
                    "catch" => args.first(),
                    "then" => args.get(1),
                    _ => None,
                };
                if callback.is_some_and(|arg| {
                    !arg.spread
                        && (body.locals[arg.value as usize].tag == TyTag::Function
                            || cx.defs[arg.value as usize].is_some_and(|d| matches!(body.ops[d as usize], Op::Closure { .. })))
                }) {
                    observed.insert(*receiver);
                }
            }
        }
        match b.term {
            Term::Return(Some(local)) if !observed.contains(&local) => {
                if matches!(body.locals[local as usize].tag, TyTag::Undefined | TyTag::Null) {
                    continue;
                }
                let Some(i) = cx.defs[local as usize] else { return false };
                // A fresh object built solely by fixed fields cannot be a thenable
                // unless it defines then or replaces its prototype.
                if matches!(body.ops[i as usize], Op::Alloc { kind: AllocKind::Object, .. })
                    && body.ops.iter().filter(|op| op.uses().contains(&local)).all(|op| {
                        matches!(op, Op::Store {base, key:Key::Static(k), ..}
                            if *base == local && !matches!(cx.atom(*k), "then" | "__proto__"))
                    })
                {
                    continue;
                }
                let Op::Call { callee: CalleeRef::Site(site), .. } = body.ops[i as usize] else { return false };
                let span = body.spans[i as usize];
                let answer = cx.facts.oracle_types.get(&(span.start, span.end));
                if answer.is_some_and(|ty| {
                    matches!(ty.tag, TyTag::PlainObject | TyTag::String | TyTag::Number | TyTag::Bool | TyTag::Undefined | TyTag::Null)
                }) {
                    continue;
                }
                let next = program.calls.targets[callee][site as usize].or_else(|| super::oracle::implementation(program, answer?.callee?));
                if !next.is_some_and(|next| handled_return(program, next, &function.calls[site as usize].shapes, active)) {
                    return false;
                }
            }
            Term::Branch { on, test: Test::Truthy, then, otherwise }
                if on < body.this()
                    && !body.locals[on as usize].captured
                    && !body.ops.iter().any(|op| op.defines() == Some(on))
                    && matches!(actuals.get(on as usize),Some(ArgShape::Literal(v)) if matches!(v.as_str(),"true"|"false")) =>
            {
                let branch = if matches!(&actuals[on as usize],ArgShape::Literal(v) if v=="true") { then } else { otherwise };
                pending.push((branch, observed));
            }
            _ => pending.extend(body.successors(block).map(|next| (next, observed.clone()))),
        }
    }
    true
}

enum CallbackResult {
    Safe,
    Discarded((String, Vec<TraceStep>)),
}

fn callback_result(
    program: &Program,
    path: &RepoPath,
    lines: &LineIndex,
    semantic: &Semantic,
    node: NodeId,
    range: Range,
) -> Option<CallbackResult> {
    let nodes = semantic.nodes();
    // The diagnostic may cover just an arrow token, or an identifier passed by reference.
    let (call, position, arg) = std::iter::once(node).chain(nodes.ancestor_ids(node)).find_map(|id| {
        let AstKind::CallExpression(call) = nodes.kind(id) else { return None };
        call.arguments.iter().enumerate().find_map(|(i, a)| {
            let arg = a.as_expression()?;
            (arg.span().start <= range.pos && range.end <= arg.span().end).then_some((call, i, arg))
        })
    })?;
    if call.arguments[..position].iter().any(|a| a.as_expression().is_none()) {
        return None;
    }
    let arg = arg.get_inner_expression();
    let span = lines.span(arg.span().start, arg.span().end);
    let registration = promises::registration(program, path, lines.span(call.span.start, call.span.end));
    let callback = registration
        .as_ref()
        .and_then(|(cx, at)| {
            let crate::model::Op::Call { args, .. } = &cx.body.ops[*at as usize] else { return None };
            promises::callback(cx, args.get(position)?.value)
        })
        .or_else(|| program.function_at(path, span).filter(|&id| program.function(id).span == span));
    let rejection = callback.map_or(Rejection::Open, |id| promises::rejection(program, id));
    if matches!(rejection, Rejection::Contained) {
        return Some(CallbackResult::Safe);
    }
    if matches!(rejection, Rejection::Open)
        && let Some(file) = program.file(path)
        && ambient_handler(&program.files[file], semantic, arg)
    {
        return Some(CallbackResult::Safe);
    }
    let (cx, at) = registration?;
    match (promises::consumption(&cx, at, position), rejection) {
        (Consumption::Observed | Consumption::Unused, _) => Some(CallbackResult::Safe),
        (Consumption::Dropped(drop), Rejection::Escapes(reject)) => {
            Some(CallbackResult::Discarded(promises::discarded(&cx, at, drop, reject)))
        }
        _ => None,
    }
}

/// A declaration without a body can still provide the contract of a synchronous
/// rejection handler. A local implementation or a parameter must be checked instead.
fn ambient_handler(facts: &crate::model::FileFacts, semantic: &Semantic, arg: &Expression) -> bool {
    let returned = match arg {
        Expression::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(b) => returned(&b.statements),
            body => body.as_expression(),
        },
        Expression::FunctionExpression(f) => f.body.as_ref().and_then(|b| returned(&b.statements)),
        _ => None,
    };
    let Some(Expression::CallExpression(c)) = returned.map(Expression::get_inner_expression) else { return false };
    if !matches!(c.callee.get_inner_expression(),Expression::StaticMemberExpression(m) if m.property.name=="catch" && !m.optional)
        || c.optional
        || !facts.oracle_types.get(&(c.span.start, c.span.end)).is_some_and(|ty| ty.bundled && ty.tag == crate::model::TyTag::Promise)
    {
        return false;
    }
    let Some(Expression::Identifier(id)) = c.arguments.first().and_then(Argument::as_expression) else { return false };
    let scoping = semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let AstKind::Function(f) = semantic.nodes().kind(scoping.symbol_declaration(symbol)) else { return false };
    f.declare
        && f.body.is_none()
        && f.return_type.as_ref().is_some_and(|ty| matches!(ty.type_annotation, oxc_ast::ast::TSType::TSVoidKeyword(_)))
}

/// `[...s]` where `s` is an element of `xs`, after `if (xs.includes('all')) return`: the element
/// spread is not that string, a narrowing TypeScript does not make.
fn excluded_by_includes(semantic: &Semantic, node: NodeId) -> bool {
    let nodes = semantic.nodes();
    let scoping = semantic.scoping();
    let spread = std::iter::once(node).chain(nodes.ancestor_ids(node)).find(|id| matches!(nodes.kind(*id), AstKind::SpreadElement(_)));
    let Some(AstKind::SpreadElement(element)) = spread.map(|id| nodes.kind(id)) else { return false };
    let symbol_of = |e: &Expression| match e.get_inner_expression() {
        Expression::Identifier(r) => r.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()),
        _ => None,
    };
    let Some(symbol) = symbol_of(&element.argument) else { return false };
    // The array `s` comes from: a callback's parameter of `xs.flatMap(…)` and the like, or `for (const s of xs)`.
    let declared = scoping.symbol_declaration(symbol);
    let array = nodes.ancestor_ids(declared).find_map(|id| match nodes.kind(id) {
        AstKind::CallExpression(call) => match call.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => Some(symbol_of(&m.object)),
            _ => Some(None),
        },
        AstKind::ForOfStatement(f) => Some(symbol_of(&f.right)),
        AstKind::Function(_) | AstKind::Program(_) => Some(None),
        _ => None,
    });
    let Some(Some(array)) = array else { return false };
    let guards = |test: &Expression| {
        matches!(test.get_inner_expression(), Expression::CallExpression(c)
            if c.arguments.len() == 1
                && matches!(c.arguments[0], Argument::StringLiteral(_))
                && matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
                    if m.property.name == "includes" && symbol_of(&m.object) == Some(array)))
    };
    let exits = |s: &Statement| match s {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => matches!(b.body.last(), Some(Statement::ReturnStatement(_) | Statement::ThrowStatement(_))),
        _ => false,
    };
    let at = nodes.kind(node).span().start;
    nodes.ancestor_ids(node).any(|id| {
        let statements = match nodes.kind(id) {
            AstKind::FunctionBody(b) => &b.statements,
            AstKind::BlockStatement(b) => &b.body,
            _ => return false,
        };
        statements
            .iter()
            .take_while(|s| s.span().end <= at)
            .any(|s| matches!(s, Statement::IfStatement(i) if guards(&i.test) && exits(&i.consequent)))
    })
}

/// What a body of one statement returns or evaluates.
fn returned<'b, 'a>(statements: &'b [Statement<'a>]) -> Option<&'b Expression<'a>> {
    match statements {
        [Statement::ExpressionStatement(s)] => Some(&s.expression),
        [Statement::ReturnStatement(r)] => r.argument.as_ref(),
        _ => None,
    }
}

/// `Promise.reject(error)` or `reject(error)` passing on what a `catch` caught: the value was never
/// this code's to choose.
fn rejects_caught(semantic: &Semantic, call: &CallExpression) -> bool {
    let Some(Expression::Identifier(id)) = call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
    else {
        return false;
    };
    let scoping = semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let nodes = semantic.nodes();
    let declaration = scoping.symbol_declaration(symbol);
    let mut around = std::iter::once(declaration).chain(nodes.ancestor_ids(declaration)).map(|id| (id, nodes.kind(id)));
    around.find_map(|(id, kind)| match kind {
        AstKind::CatchParameter(_) => Some(true),
        AstKind::ArrowFunctionExpression(_) | AstKind::Function(_) => Some(is_rejection_handler(semantic, id)),
        _ => None,
    }) == Some(true)
}

/// A function passed as `.catch(handler)` or as the second argument of `.then(…, handler)`.
fn is_rejection_handler(semantic: &Semantic, function: NodeId) -> bool {
    let nodes = semantic.nodes();
    let span = nodes.kind(function).span();
    let call = nodes.ancestor_ids(function).map(|id| nodes.kind(id)).find(|k| !matches!(k, AstKind::ParenthesizedExpression(_)));
    let Some(AstKind::CallExpression(call)) = call else { return false };
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
    let position = call.arguments.iter().position(|a| a.as_expression().is_some_and(|e| e.get_inner_expression().span() == span));
    matches!((m.property.name.as_str(), position), ("catch", Some(0)) | ("then", Some(1)))
}

/// Code in the branch of an `if` that a constant condition never takes, such as
/// `if (1 + 1 === 3) console.log(value)`, written only to be type-checked.
fn never_runs(semantic: &Semantic, node: NodeId) -> bool {
    let nodes = semantic.nodes();
    let span = nodes.kind(node).span();
    nodes.ancestor_ids(node).any(|id| match nodes.kind(id) {
        AstKind::IfStatement(s) => match constant(&s.test) {
            Some(Constant::Bool(true)) => s.alternate.as_ref().is_some_and(|a| a.span().contains_inclusive(span)),
            Some(Constant::Bool(false)) => s.consequent.span().contains_inclusive(span),
            _ => false,
        },
        _ => false,
    })
}

#[derive(PartialEq)]
enum Constant {
    Bool(bool),
    Number(f64),
}

/// The value of a condition built from boolean and number literals: `false`, `1 + 1 === 3`.
fn constant(e: &Expression) -> Option<Constant> {
    Some(match e.get_inner_expression() {
        Expression::BooleanLiteral(b) => Constant::Bool(b.value),
        Expression::NumericLiteral(n) => Constant::Number(n.value),
        Expression::BinaryExpression(b) => match (b.operator, constant(&b.left)?, constant(&b.right)?) {
            (BinaryOperator::StrictEquality, l, r) => Constant::Bool(l == r),
            (BinaryOperator::StrictInequality, l, r) => Constant::Bool(l != r),
            (BinaryOperator::Addition, Constant::Number(l), Constant::Number(r)) => Constant::Number(l + r),
            _ => return None,
        },
        _ => return None,
    })
}

fn async_in_context(semantic: &Semantic, node: NodeId) -> bool {
    let nodes = semantic.nodes();
    let mut ancestors = std::iter::once(node).chain(nodes.ancestor_ids(node));
    let context = ancestors.find(|id| {
        matches!(
            nodes.kind(*id),
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) | AstKind::MethodDefinition(_) | AstKind::ObjectMethodProperty(_)
        )
    });
    let Some(function) = context else { return false };
    let parent = match nodes.kind(function) {
        kind @ (AstKind::MethodDefinition(_) | AstKind::ObjectMethodProperty(_)) => kind,
        _ => match ancestors.by_ref().map(|id| nodes.kind(id)).find(|kind| !matches!(kind, AstKind::ParenthesizedExpression(_))) {
            Some(kind) => kind,
            None => return false,
        },
    };
    match parent {
        AstKind::ObjectMethodProperty(_) | AstKind::ObjectProperty(_) => true,
        AstKind::MethodDefinition(_) => {
            ancestors.find_map(|id| match nodes.kind(id) {
                AstKind::Class(class) => Some(!class.implements.is_empty()),
                _ => None,
            }) == Some(true)
        }
        AstKind::CallExpression(call) => {
            let span = nodes.kind(function).span();
            call.arguments.iter().any(|arg| arg.as_expression().is_some_and(|e| e.get_inner_expression().span() == span))
        }
        AstKind::NewExpression(call) => {
            let span = nodes.kind(function).span();
            call.arguments.iter().any(|arg| arg.as_expression().is_some_and(|e| e.get_inner_expression().span() == span))
        }
        _ => false,
    }
}

fn own_reexport(program: &Program, path: &RepoPath, semantic: &Semantic, node: NodeId) -> bool {
    let nodes = semantic.nodes();
    let Some(specifier) = std::iter::once(node).chain(nodes.ancestor_ids(node)).find_map(|id| match nodes.kind(id) {
        AstKind::ExportSpecifier(s) => Some(s),
        _ => None,
    }) else {
        return false;
    };
    let Some(file) = program.file(path) else { return false };
    let span = specifier.exported.span();
    let Some(export) = program.files[file].exports.iter().find(|e| e.span.start == span.start && e.span.end == span.end) else {
        return false;
    };
    match export.source {
        ExportSource::Local { .. } => true,
        ExportSource::Reexport { import, .. } | ExportSource::Namespace { import } => {
            let Resolution::File(target) = &program.resolutions[file][import] else { return false };
            let package = |p| program.workspace.package_of(p).map(|p| &p.dir);
            package(path) == package(target)
        }
    }
}

/// The files that read a type the checker could not find, in themselves or through their imports.
fn partially_typed(program: &Program, missing: &BTreeSet<RepoPath>) -> Vec<bool> {
    let mut importers: Vec<Vec<FileId>> = vec![Vec::new(); program.files.len()];
    for (file, resolutions) in program.resolutions.iter().enumerate() {
        for resolution in resolutions {
            if let Resolution::File(target) = resolution
                && let Some(target) = program.file(target)
            {
                importers[target].push(file);
            }
        }
    }
    let mut partial = vec![false; program.files.len()];
    let mut queue: Vec<FileId> = missing.iter().filter_map(|path| program.file(path)).collect();
    while let Some(file) = queue.pop() {
        if !std::mem::replace(&mut partial[file], true) {
            queue.extend(&importers[file]);
        }
    }
    partial
}

/// Whether `inconsistent-return` should leave the function around `node` alone: it declares its
/// return type, so the compiler checks every path, or its end may be unreachable through a last call
/// that never returns, such as `assert(false)` or `process.exit()`, which the rule cannot see.
fn returns_checked_elsewhere(semantic: &Semantic, node: NodeId, message: &str) -> bool {
    let nodes = semantic.nodes();
    let function = std::iter::once(node).chain(nodes.ancestor_ids(node)).find_map(|id| match nodes.kind(id) {
        AstKind::Function(f) => Some((f.return_type.is_some(), f.body.as_ref().map(|b| &b.statements))),
        AstKind::ArrowFunctionExpression(f) => {
            let statements = match &f.body {
                ArrowFunctionBody::FunctionBody(body) => Some(&body.statements),
                _ => None,
            };
            Some((f.return_type.is_some(), statements))
        }
        _ => None,
    });
    let Some((declared, statements)) = function else { return false };
    declared || message == "missingReturn" && statements.and_then(|s| s.last()).is_some_and(ends_in_call)
}

fn ends_in_call(statement: &Statement) -> bool {
    match statement {
        Statement::ExpressionStatement(s) => matches!(s.expression.without_parentheses(), Expression::CallExpression(_)),
        Statement::TryStatement(s) => s.handler.as_ref().and_then(|h| h.body.body.last()).is_some_and(ends_in_call),
        _ => false,
    }
}

fn slopzero_rule(tsrs: &str) -> Option<&'static Rule> {
    RULES.iter().copied().find(|rule| matches!(rule.run, Run::TypeAware(names) if names.contains(&tsrs)))
}

/// Built-in ES/DOM/Node prototype methods whose detached invocation requires a `this` receiver.
const BUILTIN_THIS_METHODS: &[&str] = &[
    "abort",
    "addEventListener",
    "append",
    "arrayBuffer",
    "blob",
    "clear",
    "clone",
    "close",
    "delete",
    "destroy",
    "disconnect",
    "emit",
    "end",
    "entries",
    "exec",
    "focus",
    "get",
    "getTime",
    "has",
    "json",
    "keys",
    "next",
    "observe",
    "off",
    "on",
    "once",
    "pause",
    "pipe",
    "pop",
    "postMessage",
    "push",
    "querySelector",
    "querySelectorAll",
    "read",
    "reject",
    "releaseLock",
    "removeEventListener",
    "resolve",
    "resume",
    "set",
    "shift",
    "slice",
    "splice",
    "start",
    "stop",
    "terminate",
    "test",
    "text",
    "then",
    "toISOString",
    "toString",
    "unobserve",
    "unshift",
    "values",
    "write",
];

/// Enforces `unbound-method`'s contract ("a class method that uses `this`"): drops truthiness/predicate
/// reads, `Object.getOwnPropertyDescriptor(...)?.get/set`, locals invoked only via `.call/.apply/.bind`,
/// and plain-object/interface methods when no class in the program declares a `this`-using method of that name.
fn unbound_method_safe(program: &Program, semantic: &Semantic, node: NodeId) -> bool {
    let nodes = semantic.nodes();
    let member_node = std::iter::once(node)
        .chain(nodes.ancestor_ids(node))
        .find(|id| matches!(nodes.kind(*id), AstKind::StaticMemberExpression(_) | AstKind::BindingProperty(_)));
    let Some(member_id) = member_node else { return false };
    let (prop_name, is_descriptor) = match nodes.kind(member_id) {
        AstKind::StaticMemberExpression(m) => {
            let desc = matches!(m.property.name.as_str(), "get" | "set")
                && matches!(m.object.get_inner_expression(), Expression::CallExpression(c)
                    if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(cm)
                        if cm.object.is_specific_id("Object") && cm.property.name == "getOwnPropertyDescriptor"));
            (m.property.name.as_str(), desc)
        }
        AstKind::BindingProperty(p) => {
            let oxc_ast::ast::PropertyKey::StaticIdentifier(id) = &p.key else { return false };
            (id.name.as_str(), false)
        }
        _ => return false,
    };
    if is_descriptor {
        return true;
    }
    let expr_span = nodes.kind(member_id).span();
    let mut anc = nodes.ancestor_ids(member_id).filter(|id| {
        !matches!(
            nodes.kind(*id),
            AstKind::ParenthesizedExpression(_)
                | AstKind::ChainExpression(_)
                | AstKind::TSAsExpression(_)
                | AstKind::TSNonNullExpression(_)
        )
    });
    if let Some(parent_id) = anc.next() {
        match nodes.kind(parent_id) {
            AstKind::IfStatement(s) if s.test.span().contains_inclusive(expr_span) => return true,
            AstKind::ConditionalExpression(e) if e.test.span().contains_inclusive(expr_span) => return true,
            AstKind::UnaryExpression(u)
                if matches!(u.operator, oxc_syntax::operator::UnaryOperator::LogicalNot | oxc_syntax::operator::UnaryOperator::Typeof) =>
            {
                return true;
            }
            AstKind::BinaryExpression(b)
                if matches!(
                    b.operator,
                    BinaryOperator::Equality
                        | BinaryOperator::Inequality
                        | BinaryOperator::StrictEquality
                        | BinaryOperator::StrictInequality
                ) =>
            {
                return true;
            }
            AstKind::CallExpression(c) if c.callee.is_specific_id("Boolean") => return true,
            AstKind::ExpressionStatement(_) => {}
            AstKind::ArrowFunctionExpression(arrow) if arrow.body.as_expression().is_some() => {
                if let Some(call_id) = anc.next()
                    && let AstKind::CallExpression(c) = nodes.kind(call_id)
                    && matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
                        if matches!(m.property.name.as_str(), "filter" | "some" | "every" | "find" | "findIndex"))
                {
                    return true;
                }
            }
            AstKind::VariableDeclarator(d) => {
                if let Some(sym) = d.id.get_binding_identifier().and_then(|id| id.symbol_id.get()) {
                    let scoping = semantic.scoping();
                    let mut saw_ref = false;
                    let all_bound_or_tested = scoping.get_resolved_references(sym).all(|r| {
                        saw_ref = true;
                        let r_span = nodes.kind(r.node_id()).span();
                        let Some(p) = nodes
                            .ancestor_ids(r.node_id())
                            .find(|id| !matches!(nodes.kind(*id), AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_)))
                        else {
                            return false;
                        };
                        match nodes.kind(p) {
                            AstKind::StaticMemberExpression(m)
                                if m.object.span().contains_inclusive(r_span)
                                    && matches!(m.property.name.as_str(), "call" | "apply" | "bind") =>
                            {
                                true
                            }
                            AstKind::IfStatement(s) if s.test.span().contains_inclusive(r_span) => true,
                            AstKind::UnaryExpression(u)
                                if matches!(
                                    u.operator,
                                    oxc_syntax::operator::UnaryOperator::LogicalNot | oxc_syntax::operator::UnaryOperator::Typeof
                                ) =>
                            {
                                true
                            }
                            AstKind::LogicalExpression(_) | AstKind::BinaryExpression(_) => true,
                            _ => false,
                        }
                    });
                    if saw_ref && all_bound_or_tested {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    let mut class_method_exists = false;
    let mut class_method_uses_this = false;
    for (file_idx, facts) in program.files.iter().enumerate() {
        for (fn_idx, f) in facts.functions.iter().enumerate() {
            if f.class.is_some() && f.name.as_deref() == Some(prop_name) {
                class_method_exists = true;
                if let Some(flow) = facts.flows.get(fn_idx).and_then(|o| o.as_ref()) {
                    let this_local = flow.this();
                    let uses_this = flow.ops.iter().any(|op| op.uses().contains(&this_local))
                        || flow.blocks.iter().any(|b| match b.term {
                            crate::model::Term::Return(Some(l))
                            | crate::model::Term::Throw(l)
                            | crate::model::Term::Branch { on: l, .. } => l == this_local,
                            _ => false,
                        });
                    if uses_this {
                        class_method_uses_this = true;
                        break;
                    }
                } else {
                    let _ = file_idx;
                    class_method_uses_this = true;
                    break;
                }
            }
        }
        if class_method_uses_this {
            break;
        }
    }
    if class_method_exists {
        return !class_method_uses_this;
    }
    if BUILTIN_THIS_METHODS.contains(&prop_name) {
        let declared_on_project_interface = program.files.iter().any(|facts| {
            facts
                .types
                .iter()
                .any(|t| !matches!(t.kind, crate::model::TypeKind::Class { .. }) && t.fields.iter().any(|f| f.name == prop_name))
        });
        return declared_on_project_interface;
    }
    true
}

/// `x as Record<string, unknown>` after `typeof x === 'object'` / `x !== null` narrowing.
fn guarded_unknown_record_cast(semantic: &Semantic, node: NodeId) -> bool {
    let nodes = semantic.nodes();
    let cast = std::iter::once(node).chain(nodes.ancestor_ids(node)).find_map(|id| match nodes.kind(id) {
        AstKind::TSAsExpression(e) => Some((id, &e.expression, &e.type_annotation)),
        AstKind::TSTypeAssertion(e) => Some((id, &e.expression, &e.type_annotation)),
        _ => None,
    });
    let Some((cast_id, expr, ty)) = cast else { return false };
    let is_unknown_record = match ty {
        oxc_ast::ast::TSType::TSTypeReference(r) => {
            let is_rec = matches!(&r.type_name, oxc_ast::ast::TSTypeName::IdentifierReference(id) if id.name == "Record");
            let args = r.type_arguments.as_ref().map(|a| a.params.as_slice()).unwrap_or_default();
            is_rec && matches!(args, [oxc_ast::ast::TSType::TSStringKeyword(_), oxc_ast::ast::TSType::TSUnknownKeyword(_)])
        }
        _ => false,
    };
    if !is_unknown_record {
        return false;
    }
    let Expression::Identifier(target_id) = expr.get_inner_expression() else { return false };
    let target_name = target_id.name.as_str();
    let at = nodes.kind(cast_id).span().start;
    let mentions_typeof_object = |test: &Expression| {
        let s = test.span().source_text(semantic.source_text());
        s.contains("typeof") && s.contains(target_name) && s.contains("object")
    };
    nodes.ancestor_ids(cast_id).any(|id| match nodes.kind(id) {
        AstKind::IfStatement(i) => mentions_typeof_object(&i.test),
        AstKind::ConditionalExpression(c) => mentions_typeof_object(&c.test),
        AstKind::LogicalExpression(l) => mentions_typeof_object(&l.left),
        AstKind::BlockStatement(b) => b
            .body
            .iter()
            .take_while(|s| s.span().end <= at)
            .any(|s| matches!(s, Statement::IfStatement(i) if mentions_typeof_object(&i.test))),
        AstKind::FunctionBody(b) => b
            .statements
            .iter()
            .take_while(|s| s.span().end <= at)
            .any(|s| matches!(s, Statement::IfStatement(i) if mentions_typeof_object(&i.test))),
        _ => false,
    })
}

/// Direct `return voidFn()` / `return await voidFn()` (not nested inside an array/object/expression).
fn return_void_in_void_fn(semantic: &Semantic, node: NodeId) -> bool {
    let nodes = semantic.nodes();
    let span = nodes.kind(node).span();
    let parent = nodes.ancestor_ids(node).find(|id| {
        !matches!(nodes.kind(*id), AstKind::ParenthesizedExpression(_) | AstKind::AwaitExpression(_) | AstKind::ChainExpression(_))
    });
    parent.is_some_and(|id| match nodes.kind(id) {
        AstKind::ReturnStatement(r) => r.argument.as_ref().is_some_and(|arg| {
            let mut inner = arg.get_inner_expression();
            if let Expression::AwaitExpression(a) = inner {
                inner = a.argument.get_inner_expression();
            }
            inner.span().contains_inclusive(span) && inner.span() == span
        }),
        _ => false,
    })
}

/// The innermost node around `range`: what the finding is keyed by, as every other rule's is.
fn innermost(semantic: &Semantic, range: Range) -> Option<NodeId> {
    let around = |n: &&AstNode| {
        let span = n.kind().span();
        span.start <= range.pos && range.end <= span.end
    };
    semantic.nodes().iter().filter(around).last().map(|n| n.id())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Filters;
    use crate::snapshot::Snapshot;

    fn rules_found(files: &[(&str, &str)]) -> Vec<(String, String, u32)> {
        let snapshot = Snapshot::from_texts(files);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let mut found: Vec<_> = analysis
            .findings
            .iter()
            .filter(|f| matches!(f.rule.rule().run, Run::TypeAware(_)))
            .map(|f| (f.rule.name().to_string(), f.path.to_string(), f.span.line))
            .collect();
        found.sort();
        found
    }

    #[test]
    fn checks_types_across_files_without_node_modules() {
        let found = rules_found(&[
            ("src/api.ts", "export async function save(): Promise<void> {}\nexport type Shape = 'circle' | 'square';\n"),
            (
                "src/main.ts",
                "import { save, type Shape } from './api';\nexport function area(s: Shape): number {\n  save();\n  switch (s) {\n    case 'circle': return 1;\n  }\n  return 0;\n}\n",
            ),
        ]);
        assert_eq!(
            found,
            [
                ("exhaustive-union".to_string(), "src/main.ts".to_string(), 4),
                ("floating-promise".to_string(), "src/main.ts".to_string(), 3)
            ]
        );
    }

    #[test]
    fn spans_are_byte_offsets_after_non_ascii_text() {
        let text = "// é ü 日本\nexport function f(x: string): string {\n  return x ?? 'é';\n}\n";
        let snapshot = Snapshot::from_texts(&[("a.ts", text)]);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let finding = analysis.findings.iter().find(|f| f.rule.name() == "unnecessary-condition").expect("a finding");
        assert_eq!(&text[finding.span.start as usize..finding.span.end as usize], "x");
        assert_eq!((finding.span.line, finding.span.column), (3, 10));
    }

    #[test]
    fn a_rule_that_needs_strict_null_checks_is_silent_without_them() {
        let code = "export function greet({ name = 'you' }: { name: string }) {\n  return name\n}\n";
        let strict = rules_found(&[("tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#), ("src/a.ts", code)]);
        assert_eq!(strict, [("useless-default-assignment".to_string(), "src/a.ts".to_string(), 1)]);
        assert_eq!(rules_found(&[("tsconfig.json", r#"{"compilerOptions":{"strict":false}}"#), ("src/a.ts", code)]), []);
    }

    #[test]
    fn a_spread_after_an_includes_guard_spreads_no_string() {
        let code = |guard: &str| {
            format!(
                "type TableSet = 'all' | Set<string>\nexport function union(sets: TableSet[]): TableSet {{\n  {guard}\n  return new Set(sets.flatMap((s) => [...s]))\n}}\n"
            )
        };
        let found = |guard: &str| rules_found(&[("tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#), ("src/a.ts", &code(guard))]);
        assert_eq!(found("if (sets.includes('all')) return 'all'"), []);
        assert_eq!(found("if (sets.length === 0) return 'all'"), [("misused-spread".to_string(), "src/a.ts".to_string(), 4)]);
    }

    #[test]
    fn a_rule_the_policy_turns_off_is_not_checked() {
        let snapshot = Snapshot::from_texts(&[("a.ts", "export async function f() {}\nf();\n")]);
        let ignore = ["floating-promise".to_string()];
        let filters = Filters { strict: false, only: &[], ignore: &ignore, allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let mut checks = Checks::schedule(&analysis.program, &policy);
        checks.separate(&analysis.program, None).unwrap();
        assert!(checks.finish(&analysis.program).unwrap().is_empty());
        assert!(!analysis.findings.iter().any(|f| f.rule.name() == "floating-promise"));
    }
}
