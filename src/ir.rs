use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Lang {
    TypeScript,
    Tsx,
    JavaScript,
    Python,
    Rust,
    Go,
}

impl Lang {
    pub fn from_extension(ext: &str) -> Option<Self> {
        match ext.to_ascii_lowercase().as_str() {
            "ts" | "mts" | "cts" => Some(Self::TypeScript),
            "tsx" => Some(Self::Tsx),
            "js" | "mjs" | "cjs" | "jsx" => Some(Self::JavaScript),
            "py" => Some(Self::Python),
            "rs" => Some(Self::Rust),
            "go" => Some(Self::Go),
            _ => None,
        }
    }

    pub fn family(self) -> &'static str {
        match self {
            Self::TypeScript | Self::Tsx => "ts",
            Self::JavaScript => "js",
            Self::Python => "py",
            Self::Rust => "rs",
            Self::Go => "go",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    Warn,
    Error,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Confidence {
    Medium,
    High,
}

#[derive(Debug, Clone, Serialize)]
pub struct Diagnostic {
    pub rule: &'static str,
    pub severity: Severity,
    pub confidence: Confidence,
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub message: String,
    pub help: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    /// Stable identifier used for `.sloplint.allow` baselines.
    pub fingerprint: String,
}

impl Diagnostic {
    pub fn make_fingerprint(rule: &str, file: &str, key: &str) -> String {
        format!("{rule}|{file}|{key}")
    }
}

#[derive(Debug, Clone)]
pub struct ImportEdge {
    pub spec: String,
    pub resolved: Option<String>,
    pub names: Vec<String>,
    pub is_type_only: bool,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct ExportDecl {
    pub name: String,
    pub kind: &'static str,
    pub line: usize,
    pub is_reexport: bool,
}

#[derive(Debug, Clone)]
pub struct FnDecl {
    pub name: String,
    pub owner_type: Option<String>,
    pub line: usize,
    pub end_line: usize,
    pub params: Vec<String>,
    pub body_lines: usize,
    pub cognitive: usize,
    pub max_nesting: usize,
    pub is_exported: bool,
    pub is_test: bool,
    /// When the entire body is a trivial forwarding call `fn(same_params)`.
    pub delegates_to: Option<String>,
    /// True if function mutates `this`/`self` fields or calls mutating methods.
    pub mutates_state: bool,
    /// Number of assertions/expectations inside a test body.
    pub assertion_count: usize,
    /// True if a test body contains a tautological assertion like `expect(true).toBe(true)`.
    pub has_tautology: bool,
}

#[derive(Debug, Clone)]
pub struct FieldAccess {
    pub field: String,
    pub line: usize,
    pub is_private_like: bool,
}

#[derive(Debug, Clone)]
pub struct CatchSite {
    pub line: usize,
    pub is_empty: bool,
    pub is_fail_open: bool,
}

#[derive(Debug, Clone)]
pub struct EscapeHatch {
    pub line: usize,
    pub col: usize,
    pub kind: &'static str,
}

#[derive(Debug, Clone)]
pub struct TimeCall {
    pub line: usize,
    pub col: usize,
    pub callee: String,
}

#[derive(Debug, Clone)]
pub struct CommentItem {
    pub line: usize,
    pub col: usize,
    pub text: String,
}

#[derive(Debug, Clone)]
pub struct NormToken {
    pub sym: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Suppression {
    pub line: usize,
    pub rule: String,
    pub has_reason: bool,
}

#[derive(Debug, Clone)]
pub struct FileFacts {
    pub rel_path: String,
    pub lang: Lang,
    pub is_test: bool,
    pub is_entry: bool,
    pub source_lines: Vec<String>,
    pub imports: Vec<ImportEdge>,
    pub exports: Vec<ExportDecl>,
    pub functions: Vec<FnDecl>,
    pub field_accesses: Vec<FieldAccess>,
    pub catches: Vec<CatchSite>,
    pub escape_hatches: Vec<EscapeHatch>,
    pub time_calls: Vec<TimeCall>,
    pub comments: Vec<CommentItem>,
    pub tokens: Vec<NormToken>,
    pub suppressions: Vec<Suppression>,
    /// Raw identifiers referenced anywhere in the file (for cross-file unused-export verification).
    pub referenced_names: HashSet<String>,
    /// True if the file uses fake/mock timers (`vi.useFakeTimers`, `jest.useFakeTimers`, `sinon.useFakeTimers`).
    pub uses_fake_timers: bool,
}

#[derive(Debug, Default)]
pub struct Workspace {
    pub files: BTreeMap<String, FileFacts>,
    /// Module-to-module import graph (excluding type-only imports).
    pub runtime_edges: HashMap<String, Vec<(String, usize)>>,
    /// All import edges (including type-only, for unused-export tracking).
    pub all_edges: HashMap<String, Vec<String>>,
}

impl FileFacts {
    pub fn line_text(&self, line: usize) -> Option<&str> {
        if line == 0 {
            return None;
        }
        self.source_lines.get(line - 1).map(|s| s.as_str())
    }

    pub fn is_suppressed(&self, rule: &str, line: usize) -> bool {
        self.suppressions.iter().any(|s| {
            s.has_reason
                && (s.rule == rule || s.rule == "*")
                && (s.line == line || s.line + 1 == line)
        })
    }
}

pub fn is_test_path(rel_path: &str) -> bool {
    let p = rel_path.replace('\\', "/");
    let lower = p.to_ascii_lowercase();
    lower.contains("/__tests__/")
        || lower.starts_with("__tests__/")
        || lower.contains("/tests/")
        || lower.starts_with("tests/")
        || lower.contains("/test/")
        || lower.starts_with("test/")
        || lower.contains("/e2e/")
        || lower.starts_with("e2e/")
        || lower.contains(".test.")
        || lower.contains(".spec.")
        || lower.ends_with("_test.go")
        || lower.ends_with("_test.rs")
        || lower.ends_with("_test.py")
        || PathBuf::from(&lower)
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.starts_with("test_"))
}

pub fn is_entry_path(rel_path: &str) -> bool {
    let pb = PathBuf::from(rel_path);
    let name = pb.file_name().and_then(|n| n.to_str()).unwrap_or("");
    matches!(
        name,
        "index.ts"
            | "index.tsx"
            | "index.js"
            | "index.mjs"
            | "index.cjs"
            | "main.ts"
            | "main.js"
            | "main.rs"
            | "lib.rs"
            | "mod.rs"
            | "main.go"
            | "__init__.py"
            | "__main__.py"
            | "cli.ts"
            | "cli.js"
    ) || rel_path.starts_with("bin/")
        || rel_path.contains("/bin/")
        || rel_path.contains("/pages/")
        || rel_path.contains("/routes/")
        || rel_path.contains("/app/")
}
