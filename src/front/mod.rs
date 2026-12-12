//! The edge: the only module that names the parser. Everything it returns is plain data.

mod extract;
mod fingerprint;
pub mod local;
mod resolve;
mod suppress;

use crate::finding::{Finding, Level, MODULE_ANCHOR};
use crate::model::{FileFacts, FileKind, RepoPath};
use crate::rules::{RULES, Rule, Run};
use oxc_allocator::Allocator;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::SourceType;

pub use local::LocalCheck;
pub use resolve::Resolver;

pub static PARSE_ERROR: Rule = Rule {
    id: "parse-error",
    summary: "A file the TypeScript parser rejects; no other rule can see into it",
    help: "fix the syntax error",
    default: Level::Error,
    suppressible: false,
    run: Run::Core,
};

/// What the edge needs to know about a file beyond its text.
pub struct FilePolicy {
    pub kind: FileKind,
}

pub struct FileAnalysis {
    pub facts: FileFacts,
    pub findings: Vec<Finding>,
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
            suppressions: Vec::new(),
        };
        return FileAnalysis { facts, findings: vec![finding] };
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).with_cfg(true).build(&parsed.program).semantic;
    let cx = local::Cx::new(&semantic, path, &lines);
    let kind = match policy.kind {
        FileKind::Source if extract::has_module_level_tests(&cx) => FileKind::Test,
        kind => kind,
    };
    let facts = FileFacts {
        path: path.clone(),
        kind,
        parsed: true,
        imports: extract::imports(&cx),
        suppressions: suppress::directives(&cx),
    };
    let mut findings = Vec::new();
    if kind != FileKind::Generated {
        for rule in RULES {
            if let Run::Local(check) = rule.run {
                check(&cx, &mut findings);
            }
        }
    }
    FileAnalysis { facts, findings }
}
