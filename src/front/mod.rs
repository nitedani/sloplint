//! The edge: the only module that names the parser. Everything it returns is plain data.

mod args;
mod awaits;
mod casts;
mod constant_dial;
mod constructor_projection;
mod decisions;
mod decls;
mod elements;
mod extract;
mod fingerprint;
mod flow;
mod functions;
mod generated_encoder;
mod import_emission;
mod index;
mod index_policy;
mod issue_path;
mod length_unit;
pub mod library;
mod listener_dispatch;
mod literal_catalog;
pub mod local;
mod machines;
mod names;
mod narrowing;
pub mod oracle;
mod react;
mod regexp_language;
mod renders;
mod resolve;
mod response_encoding;
mod retry_protocol;
pub(crate) mod retry_snapshot;
pub mod rewrite;
mod seams;
mod state;
pub mod study_bindings;
pub mod study_bodies;
pub mod study_buffers;
pub mod study_captured_constant;
pub mod study_chunks;
pub mod study_countdown;
pub mod study_cursor_skip;
pub mod study_cyclic_next_hop;
pub mod study_drain;
pub mod study_elapsed;
pub mod study_equality_match;
pub mod study_export_order;
pub mod study_fields;
pub mod study_form_redecode;
pub mod study_half_open;
pub mod study_histogram;
pub mod study_hydration;
pub mod study_invalidation;
pub mod study_latest;
pub mod study_leases;
pub mod study_limits;
pub(crate) mod study_line_break;
pub mod study_logical_clock;
pub mod study_memo;
pub(crate) mod study_metric_quoting;
pub(crate) mod study_missed_abort;
pub mod study_namespace_default;
pub mod study_negotiation;
pub mod study_once;
pub mod study_parity;
pub mod study_pointer;
pub mod study_publication;
pub mod study_redaction;
pub mod study_removal;
pub mod study_replace_template;
pub mod study_replay;
pub mod study_response_completion;
pub mod study_restart;
pub mod study_retry_input;
pub mod study_reviver_pollution;
pub mod study_route_match;
pub mod study_same_value;
pub mod study_schema;
pub mod study_scopes;
pub mod study_semaphore;
pub mod study_sourcemaps;
pub mod study_spent_throttle;
pub mod study_subscribe_gap;
pub mod study_thenable_slot;
pub(crate) mod study_trie_pruning;
pub mod study_upsert;
pub mod study_wake;
mod suppress;
mod transaction;
pub mod typecheck;
mod unions;
mod wire_identity;

use crate::config::Policy;
use crate::finding::{Finding, MODULE_ANCHOR};
use crate::model::{FileFacts, FileKind, JsxRuntime, NameUses, RepoPath, Seams, SourceFacts};
use crate::rules::{Category, Lane, Priority, RULES, Rule, Run};
use oxc_allocator::Allocator;
use oxc_parser::{Parser, ParserReturn};
use oxc_semantic::{Semantic, SemanticBuilder};
use oxc_span::SourceType;

pub use local::LocalCheck;
pub use resolve::{Entry, Resolver};
pub use suppress::parse as parse_directive;

pub static PARSE_ERROR: Rule = Rule {
    id: "parse-error",
    summary: "A file the TypeScript parser rejects; no other rule can see into it",
    help: "fix the syntax error",
    profile: None,
    priority: Priority::P1,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: false,
    max: None,
    run: Run::Core,
    rewitness: None,
};

/// What the edge needs to know about a file beyond its text.
pub struct FilePolicy<'p> {
    pub kind: FileKind,
    pub jsx: JsxRuntime,
    /// The package is published at 1.0 or later, so it has users of old forms to migrate.
    pub released: bool,
    /// A command-line entry, which owns the process: see `Workspace::is_bin`.
    pub bin: bool,
    pub policy: &'p Policy,
}

pub struct FileAnalysis {
    pub facts: FileFacts,
    pub findings: Vec<Finding>,
}

/// A tool's config, or a Vike `+config` file: the files whose path strings may name entries.
fn is_tool_config(path: &RepoPath, kind: FileKind) -> bool {
    kind == FileKind::Config || path.file_name().starts_with("+config.")
}

pub fn analyze_file(path: &RepoPath, text: &str, policy: &FilePolicy) -> FileAnalysis {
    let allocator = Allocator::default();
    let parsed = parse(&allocator, path, text);
    let lines = local::LineIndex::new(text);
    if let Some(error) = parsed.diagnostics.iter().next() {
        let start = error.labels.first().map_or(0, |l| l.offset());
        let span = lines.span(start, start);
        let message = format!("the parser rejects this file: {}", error.message);
        let finding = Finding::new(&PARSE_ERROR, path, span, MODULE_ANCHOR, &error.message, message);
        let facts = FileFacts::from(SourceFacts {
            path: path.clone(),
            kind: policy.kind,
            parsed: false,
            imports: Vec::new(),
            exports: Vec::new(),
            stars: Vec::new(),
            globs: Vec::new(),
            open_imports: Vec::new(),
            config_paths: Vec::new(),
            suppressions: Vec::new(),
            functions: Vec::new(),
            statements: Vec::new(),
            types: Vec::new(),
            shapes: Vec::new(),
            member_reads: Vec::new(),
            env_reads: Vec::new(),
            comment_refs: Vec::new(),
            decisions: Vec::new(),
            components: Vec::new(),
            class_states: Vec::new(),
            module_state_slots: Vec::new(),
            seams: Seams::default(),
            async_traces: Vec::new(),
            renders: Vec::new(),
            names: NameUses::default(),
            unions: Vec::new(),
            literal_tests: Vec::new(),
            decls: Vec::new(),
            machines: Vec::new(),
            casts: Vec::new(),
            initializer: None,
            flows: Vec::new(),
            atoms: Vec::new(),
            regexes: Vec::new(),
            imported_sites: Vec::new(),
            type_exposers: Vec::new(),
            references: Default::default(),
            lines: (0, 0),
            rewrites: Default::default(),
            constant_dial: Default::default(),
            wire_identity: Default::default(),
            transaction: Default::default(),
            listener_dispatch: Default::default(),
            retry_protocol: Default::default(),
            literal_catalog: Default::default(),
            constructor_projection: Default::default(),
            regexp_language: Default::default(),
            index_policy: Default::default(),
            import_emission: Default::default(),
            response_encoding: Default::default(),
            generated_encoder: Default::default(),
            retry_snapshot: Default::default(),
            length_unit: Default::default(),
            abort_compositions: Vec::new(),
            issue_paths: Vec::new(),
        });
        return FileAnalysis { facts, findings: vec![finding] };
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).with_cfg(true).build(&parsed.program).semantic;
    let cx = local::Cx::new(&semantic, path, &lines, kind(&semantic, policy.kind), policy);
    let facts = extract(&cx, true);
    let mut findings = Vec::new();
    if cx.kind != FileKind::Generated {
        for rule in RULES {
            if let Run::Local(check) | Run::LocalAndMarkdown(check, _) | Run::LocalAndProgram(check, _) = rule.run {
                check(&cx, &mut findings);
            }
        }
        // One walk per pack, for the packs the registry has rules of.
        for pack in local::Pack::ALL.into_iter().filter(|p| RULES.iter().any(|r| matches!(r.run, Run::Pack(q) if q == *p))) {
            pack.walk()(&cx, &mut findings);
        }
    }
    FileAnalysis { facts, findings }
}

/// The facts of one file's text without running any rule or lowering its bodies, or `None` when
/// the parser rejects it. Reads old revisions as well as the head.
pub fn facts(path: &RepoPath, text: &str, policy: &FilePolicy) -> Option<FileFacts> {
    let allocator = Allocator::default();
    let parsed = parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let lines = local::LineIndex::new(text);
    let semantic = SemanticBuilder::new().with_build_nodes(true).with_cfg(true).build(&parsed.program).semantic;
    Some(extract(&local::Cx::new(&semantic, path, &lines, kind(&semantic, policy.kind), policy), false))
}

fn parse<'a>(allocator: &'a Allocator, path: &RepoPath, text: &'a str) -> ParserReturn<'a> {
    #[cfg(test)]
    tests::count_parse(path);
    let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
    Parser::new(allocator, text, source_type).parse()
}

/// A source file with tests at module level is a test file, and one of ambient declarations only is a declaration file.
fn kind(semantic: &Semantic, kind: FileKind) -> FileKind {
    match kind {
        FileKind::Source if extract::has_module_level_tests(semantic) => FileKind::Test,
        FileKind::Source if extract::is_ambient(semantic) => FileKind::Declaration,
        kind => kind,
    }
}

/// The file's facts; with `lower`, each function body lowered for the flow engines too.
fn extract(cx: &local::Cx, lower: bool) -> FileFacts {
    let path = cx.path();
    let (module, _) = library::imports(cx);
    // A const alias calls the imported function but still owns its declaration, initialization
    // order and local readers. Keep the syntactic bindings for declaration edits.
    let mut bindings = module.bindings.clone();
    library::bind(cx, &module.imports, &mut bindings);
    let mut functions = functions::functions(cx, &bindings);
    let mut statements = if cx.kind == FileKind::Source { elements::statements(cx) } else { Vec::new() };
    suppress::mark(cx, functions.iter_mut().flat_map(|f| &mut f.elements).chain(&mut statements));
    let types = functions::types(cx, &bindings);
    let decls = decls::decls(cx, &module, &functions, &types);
    let lowered = if lower { flow::lower(cx, &functions, &bindings) } else { flow::Lowered::default() };
    let source = cx.kind == FileKind::Source;
    let references = if source { local::low_cohesion_module::module_references(cx, &functions) } else { Default::default() };
    FileFacts::from(SourceFacts {
        path: path.clone(),
        kind: cx.kind,
        parsed: true,
        config_paths: if is_tool_config(path, cx.kind) { extract::path_literals(cx) } else { Vec::new() },
        suppressions: suppress::directives(cx),
        types,
        shapes: functions::shapes(cx),
        member_reads: functions::member_reads(cx, &bindings),
        env_reads: extract::env_reads(cx),
        comment_refs: extract::comment_refs(cx),
        decisions: decisions::decisions(cx, &functions),
        components: react::components(cx, &functions),
        class_states: state::class_states(cx),
        module_state_slots: state::module_state_slots(cx),
        seams: seams::seams(cx, &functions, &bindings),
        async_traces: awaits::traces(cx, &functions),
        renders: renders::renders(cx, &bindings, &functions),
        names: names::names(cx),
        unions: unions::unions(cx),
        literal_tests: unions::literal_tests(cx, &functions),
        machines: machines::machines(cx, &bindings, &functions),
        casts: casts::casts(cx, &bindings, &functions),
        initializer: lowered.initializer,
        flows: lowered.flows,
        atoms: lowered.atoms,
        regexes: lowered.regexes,
        imported_sites: machines::imported_sites(cx, &bindings),
        type_exposers: if source { extract::type_exposers(cx, &module.exports) } else { Vec::new() },
        references,
        lines: if source { local::low_cohesion_module::lines(cx.semantic) } else { (0, 0) },
        rewrites: local::redundant_array_pass::candidates(cx),
        constant_dial: constant_dial::extract(cx, &bindings),
        wire_identity: wire_identity::extract(cx, &bindings),
        transaction: transaction::extract(cx, &bindings),
        listener_dispatch: listener_dispatch::extract(cx, &bindings),
        retry_protocol: retry_protocol::extract(cx, &bindings),
        literal_catalog: literal_catalog::extract(cx),
        constructor_projection: constructor_projection::extract(cx, &module.imports, &module.bindings),
        regexp_language: regexp_language::extract(cx, &module.bindings),
        index_policy: index_policy::extract(cx, &module.bindings),
        import_emission: import_emission::extract(cx, &module.bindings),
        response_encoding: response_encoding::extract(cx, &module.bindings),
        generated_encoder: generated_encoder::extract(cx, &module.bindings),
        retry_snapshot: retry_snapshot::extract(cx),
        abort_compositions: study_missed_abort::extract(cx),
        issue_paths: issue_path::extract(cx),
        length_unit: length_unit::extract(cx, &module.bindings),
        decls,
        functions,
        statements,
        imports: module.imports,
        exports: module.exports,
        stars: module.stars,
        globs: module.globs,
        open_imports: module.open_imports,
    })
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::model::RepoPath;
    use crate::snapshot::Snapshot;
    use std::collections::BTreeMap;
    use std::sync::Mutex;

    /// Parses by file path, for tests that count them; each test names files of its own.
    static PARSES: Mutex<BTreeMap<String, usize>> = Mutex::new(BTreeMap::new());

    pub(super) fn count_parse(path: &RepoPath) {
        *PARSES.lock().unwrap().entry(path.to_string()).or_default() += 1;
    }

    /// Module references, exposed types and line counts are facts of the one parse: the program's
    /// rules read them without parsing a file again.
    #[test]
    fn analysis_parses_each_file_once() {
        let big: String =
            (0..30).map(|i| format!("export function f{i}(a: number) {{\n{}  return a\n}}\n", "  a = a + 1\n".repeat(19))).collect();
        let texts = [
            ("parse-count/package.json", r#"{ "name": "app", "private": true }"#),
            (
                "parse-count/src/options.ts",
                "interface Options { depth: number }\nexport type { Options }\nlet runs = 0\n\
                 export function run(options: Options) { runs += 1; return options.depth + runs }\n\
                 export const spare = 1\nrun({ depth: 1 })\n",
            ),
            (
                "parse-count/src/main.ts",
                "import { run } from './options'\nimport { f0 } from './big'\nconsole.info(run({ depth: 2 }), f0(1))\n",
            ),
            ("parse-count/src/big.ts", &big),
        ];
        let snapshot = Snapshot::from_texts(&texts);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();

        let rules: Vec<(&str, &str)> = analysis.findings.iter().map(|f| (f.rule.name(), f.path.as_str())).collect();
        assert!(rules.contains(&("god-module", "parse-count/src/big.ts")), "{rules:?}");
        let unused: Vec<&str> = analysis.findings.iter().filter(|f| f.rule.name() == "unused-export").map(|f| f.message.as_str()).collect();
        assert!(unused.iter().any(|m| m.contains("`spare`")) && !unused.iter().any(|m| m.contains("`Options`")), "{unused:?}");
        let parses = PARSES.lock().unwrap();
        for (path, _) in texts.iter().filter(|(path, _)| path.ends_with(".ts")) {
            assert_eq!(parses.get(*path), Some(&1), "{path}");
        }
    }
}
