//! The edge: the only module that names the parser. Everything it returns is plain data.

mod args;
mod awaits;
mod casts;
mod decisions;
mod decls;
mod elements;
mod extract;
mod fingerprint;
mod flow;
mod functions;
mod index;
pub mod library;
pub mod local;
mod machines;
mod names;
mod narrowing;
pub mod oracle;
mod react;
mod renders;
mod resolve;
mod seams;
mod state;
mod suppress;
pub mod typecheck;
mod unions;

use crate::config::Policy;
use crate::finding::{Finding, MODULE_ANCHOR};
use crate::model::{FileFacts, FileKind, JsxRuntime, NameUses, RepoPath, Seams};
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
        let facts = FileFacts {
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
            flows: Vec::new(),
            atoms: Vec::new(),
            regexes: Vec::new(),
            pending: Vec::new(),
            oracle_types: Default::default(),
            imported_sites: Vec::new(),
        };
        return FileAnalysis { facts, findings: vec![finding] };
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).with_cfg(true).build(&parsed.program).semantic;
    let cx = local::Cx::new(&semantic, path, &lines, kind(&semantic, policy.kind), policy);
    let facts = extract(&cx, true);
    let mut findings = Vec::new();
    if cx.kind != FileKind::Generated {
        for rule in RULES {
            if let Run::Local(check) | Run::LocalAndMarkdown(check, _) = rule.run {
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
    let module = extract::module(cx);
    let functions = functions::functions(cx, &module.bindings);
    let types = functions::types(cx, &module.bindings);
    let decls = decls::decls(cx, &module, &functions, &types);
    let lowered = if lower { flow::lower(cx, &functions, &module.bindings) } else { flow::Lowered::default() };
    FileFacts {
        path: path.clone(),
        kind: cx.kind,
        parsed: true,
        config_paths: if is_tool_config(path, cx.kind) { extract::path_literals(cx) } else { Vec::new() },
        suppressions: suppress::directives(cx),
        types,
        shapes: functions::shapes(cx),
        member_reads: functions::member_reads(cx, &module.bindings),
        env_reads: extract::env_reads(cx),
        comment_refs: extract::comment_refs(cx),
        decisions: decisions::decisions(cx, &functions),
        components: react::components(cx, &functions),
        class_states: state::class_states(cx),
        module_state_slots: state::module_state_slots(cx),
        seams: seams::seams(cx, &functions, &module.bindings),
        async_traces: awaits::traces(cx, &functions),
        renders: renders::renders(cx, &module.bindings, &functions),
        names: names::names(cx),
        unions: unions::unions(cx),
        literal_tests: unions::literal_tests(cx, &functions),
        machines: machines::machines(cx, &module.bindings, &functions),
        casts: casts::casts(cx, &module.bindings, &functions),
        flows: lowered.flows,
        atoms: lowered.atoms,
        regexes: lowered.regexes,
        pending: Vec::new(),
        oracle_types: Default::default(),
        imported_sites: machines::imported_sites(cx, &module.bindings),
        decls,
        functions,
        imports: module.imports,
        exports: module.exports,
        stars: module.stars,
        globs: module.globs,
        open_imports: module.open_imports,
    }
}
