//! The edge: the only module that names the parser. Everything it returns is plain data.

mod elements;
mod extract;
mod fingerprint;
mod functions;
pub mod local;
mod narrowing;
mod resolve;
mod suppress;
pub mod typecheck;

use crate::config::Policy;
use crate::finding::{Finding, MODULE_ANCHOR};
use crate::model::{FileFacts, FileKind, JsxRuntime, RepoPath};
use crate::rules::{Category, Priority, RULES, Rule, Run};
use oxc_allocator::Allocator;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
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
    let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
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
        };
        return FileAnalysis { facts, findings: vec![finding] };
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).with_cfg(true).build(&parsed.program).semantic;
    let kind = match policy.kind {
        FileKind::Source if extract::has_module_level_tests(&semantic) => FileKind::Test,
        FileKind::Source if extract::is_ambient(&semantic) => FileKind::Declaration,
        kind => kind,
    };
    let cx = local::Cx::new(&semantic, path, &lines, kind, policy);
    let module = extract::module(&cx);
    let facts = FileFacts {
        path: path.clone(),
        kind,
        parsed: true,
        imports: module.imports,
        exports: module.exports,
        stars: module.stars,
        globs: module.globs,
        open_imports: module.open_imports,
        config_paths: if is_tool_config(path, kind) { extract::path_literals(&cx) } else { Vec::new() },
        suppressions: suppress::directives(&cx),
        functions: functions::functions(&cx, &module.bindings),
        types: functions::types(&cx, &module.bindings),
        shapes: functions::shapes(&cx),
        member_reads: functions::member_reads(&cx, &module.bindings),
        env_reads: extract::env_reads(&cx),
        comment_refs: extract::comment_refs(&cx),
    };
    let mut findings = Vec::new();
    if kind != FileKind::Generated {
        for rule in RULES {
            if let Run::Local(check) | Run::LocalAndMarkdown(check, _) = rule.run {
                check(&cx, &mut findings);
            }
        }
    }
    FileAnalysis { facts, findings }
}
