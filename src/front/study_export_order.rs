//! Front-end extractor for `--study export-order` (Generated Conditional Exports Order Prover).
//!
//! Parses every workspace `package.json` with an exact-order recursive-descent JSON parser
//! (detecting duplicate keys and preserving source spans), resolves static build-hook generator
//! scripts via Oxc (`*.config.*` / build scripts -> relative generator imports), extracts ordered
//! object-literal templates written to `<pkg>.exports`, detects unmodeled producer features
//! (object spreads, computed condition keys, duplicate keys, unresolved generator imports), and
//! emits a parser-free `ExportOrderProgramIr` for `src/study/export_order.rs`.

use crate::front::local::LineIndex;
use crate::model::Program;
use crate::workspace;
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Declaration,
    ExportDefaultDeclarationKind, Expression, FunctionBody, ImportDeclarationSpecifier, ObjectExpression, ObjectPropertyKind, PropertyKey,
    Statement, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_SUBPATHS: usize = 512;
pub const MAX_CONDITIONS: usize = 8;
pub const MAX_NESTING: usize = 8;
pub const MAX_VISITS: usize = 1_000_000;

const MAX_JSON_DEPTH: usize = 64;
const MAX_LOCAL_RESOLVE_DEPTH: usize = 4;

const NON_PROD_SEGMENTS: &[&str] = &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "mocks", "__mocks__", "__tests__", "corpus"];

const BUILD_HOOK_NAMES: &[&str] = &["onSuccess", "buildEnd", "afterBuild", "closeBundle", "writeBundle", "afterEmit", "postBuild"];
const BUILD_ENTRY_NAMES: &[&str] = &["entry", "entries", "input", "entryPoints"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CondBranch {
    pub key: String,
    pub key_site: ExportSite,
    pub value: ExportTree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExportTree {
    Target { value: String, site: ExportSite },
    Null { site: ExportSite },
    Conditions { entries: Vec<CondBranch>, site: ExportSite },
    Array { items: Vec<ExportTree>, site: ExportSite },
    Unmodeled { reason: String, site: ExportSite },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubpathExportIr {
    pub subpath: String,
    pub subpath_site: ExportSite,
    pub is_pattern: bool,
    pub tree: ExportTree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestIr {
    pub manifest_path: String,
    pub package_dir: String,
    pub package_name: String,
    pub digest: String,
    pub exports_site: Option<ExportSite>,
    pub subpaths: Vec<SubpathExportIr>,
    pub subpaths_exceeded: Option<usize>,
    pub has_conditional_exports: bool,
    pub manifest_unknowns: Vec<(String, ExportSite)>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum TemplateSlotKey {
    Root,
    LiteralSubpath(String),
    DynamicSubpath,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratorTemplateIr {
    pub slot: TemplateSlotKey,
    pub site: ExportSite,
    pub tree: ExportTree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratorIr {
    pub path: String,
    pub fn_name: String,
    pub fn_site: ExportSite,
    pub digest: String,
    pub templates: Vec<GeneratorTemplateIr>,
    pub root_entry: Option<String>,
    pub unknown_reasons: Vec<(String, ExportSite)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HookLinkKind {
    Resolved { generator_idx: usize },
    UnresolvedImport { specifier: String },
    MissingExport { generator_path: String, export_name: String },
    NotExportGenerator { generator_path: String, export_name: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildHookLinkIr {
    pub manifest_path: String,
    pub config_path: String,
    pub config_digest: String,
    pub hook_site: ExportSite,
    pub link: HookLinkKind,
    pub entry_list: Option<Vec<String>>,
    pub entry_list_unknown: Option<String>,
    pub build_entry_mismatch: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExportOrderProgramIr {
    pub manifests: Vec<ManifestIr>,
    pub generators: Vec<GeneratorIr>,
    pub links: Vec<BuildHookLinkIr>,
}

// ---------------------------------------------------------------------------
// Entry Point
// ---------------------------------------------------------------------------

/// Extracts all workspace `package.json#exports` manifests, static build-hook links,
/// and ordered conditional export generator templates deterministically.
pub fn extract_program(program: &Program) -> ExportOrderProgramIr {
    let mut snapshot_texts: BTreeMap<String, &str> = BTreeMap::new();
    for (path, text) in program.snapshot.texts() {
        let s = path.as_str();
        if is_non_prod_path(s) {
            continue;
        }
        snapshot_texts.insert(s.to_string(), text.as_ref());
    }

    // 1. Parse every workspace package.json preserving exact source key order.
    let mut manifests_by_dir: BTreeMap<String, ManifestIr> = BTreeMap::new();
    for (path, text) in &snapshot_texts {
        if path == "package.json" || path.ends_with("/package.json") {
            let manifest = parse_manifest(path, text);
            manifests_by_dir.insert(manifest.package_dir.clone(), manifest);
        }
    }

    if manifests_by_dir.is_empty() {
        return ExportOrderProgramIr::default();
    }

    // 2. Discover build-hook / script links in every package directory and extract referenced generators.
    let mut generator_index: BTreeMap<(String, String), usize> = BTreeMap::new();
    let mut generators: Vec<GeneratorIr> = Vec::new();
    let mut links: Vec<BuildHookLinkIr> = Vec::new();

    for (path, text) in &snapshot_texts {
        if !is_js_ts_file(path) {
            continue;
        }
        let dir = workspace::parent(path);
        let Some(manifest) = manifests_by_dir.get(dir) else { continue };
        let raw_links = extract_config_links(path, text, &manifest.manifest_path, &snapshot_texts);
        for raw in raw_links {
            let link_kind = match raw.target {
                RawHookTarget::Unresolved { specifier } => HookLinkKind::UnresolvedImport { specifier },
                RawHookTarget::Resolved { gen_path, export_name } => {
                    let key = (gen_path.clone(), export_name.clone());
                    if let Some(&idx) = generator_index.get(&key) {
                        HookLinkKind::Resolved { generator_idx: idx }
                    } else if let Some(&gen_text) = snapshot_texts.get(&gen_path) {
                        match extract_generator_fn(&gen_path, gen_text, &export_name) {
                            GeneratorExtractOutcome::Extracted(generator) => {
                                let idx = generators.len();
                                generators.push(*generator);
                                generator_index.insert(key, idx);
                                HookLinkKind::Resolved { generator_idx: idx }
                            }
                            GeneratorExtractOutcome::MissingExport => {
                                if raw.from_build_hook {
                                    HookLinkKind::MissingExport { generator_path: gen_path, export_name }
                                } else {
                                    continue;
                                }
                            }
                            GeneratorExtractOutcome::NotExportWriter => {
                                if raw.from_build_hook {
                                    HookLinkKind::NotExportGenerator { generator_path: gen_path, export_name }
                                } else {
                                    continue;
                                }
                            }
                        }
                    } else {
                        HookLinkKind::UnresolvedImport { specifier: gen_path }
                    }
                }
            };
            links.push(BuildHookLinkIr {
                manifest_path: manifest.manifest_path.clone(),
                config_path: path.clone(),
                config_digest: digest_text(text),
                hook_site: raw.hook_site,
                link: link_kind,
                entry_list: raw.entry_list,
                entry_list_unknown: raw.entry_list_unknown,
                build_entry_mismatch: raw.build_entry_mismatch,
            });
        }
    }

    // Keep manifests that either have conditional exports, have manifest unknowns, or are linked to a hook.
    let linked_manifests: BTreeSet<String> = links.iter().map(|l| l.manifest_path.clone()).collect();
    let mut manifests: Vec<ManifestIr> = manifests_by_dir
        .into_values()
        .filter(|m| {
            m.has_conditional_exports
                || !m.manifest_unknowns.is_empty()
                || m.subpaths_exceeded.is_some()
                || linked_manifests.contains(&m.manifest_path)
        })
        .collect();

    manifests.sort_by(|a, b| a.manifest_path.cmp(&b.manifest_path));
    links.sort_by(|a, b| {
        a.manifest_path
            .cmp(&b.manifest_path)
            .then_with(|| a.config_path.cmp(&b.config_path))
            .then_with(|| a.hook_site.line.cmp(&b.hook_site.line))
            .then_with(|| a.hook_site.column.cmp(&b.hook_site.column))
    });

    ExportOrderProgramIr { manifests, generators, links }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn is_js_ts_file(path: &str) -> bool {
    if path.ends_with(".d.ts") || path.ends_with(".d.mts") || path.ends_with(".d.cts") {
        return false;
    }
    matches!(path.rsplit_once('.').map(|(_, ext)| ext), Some("ts" | "tsx" | "mts" | "cts" | "js" | "jsx" | "mjs" | "cjs"))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn make_site_offsets(path: &str, text: &str, lines: &LineIndex<'_>, start: u32, end: u32, label: impl Into<String>) -> ExportSite {
    let sp = lines.span(start, end);
    let raw = text.get(start as usize..end as usize).unwrap_or("");
    ExportSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.into(), excerpt: trim_excerpt(raw, 220) }
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> ExportSite {
    make_site_offsets(path, text, lines, span.start, span.end, label)
}

fn trim_excerpt(raw: &str, max_chars: usize) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_chars {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}

// ---------------------------------------------------------------------------
// Order-Preserving Recursive-Descent JSON Parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct JsonSpan {
    start: u32,
    end: u32,
}

#[derive(Debug, Clone)]
struct JsonEntry {
    key: String,
    key_span: JsonSpan,
    value: JsonValue,
}

#[derive(Debug, Clone)]
enum JsonKind {
    Null,
    Bool,
    Number,
    Str(String),
    Array(Vec<JsonValue>),
    Object { entries: Vec<JsonEntry>, duplicates: Vec<(String, JsonSpan)> },
}

#[derive(Debug, Clone)]
struct JsonValue {
    span: JsonSpan,
    kind: JsonKind,
}

struct JsonParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        let mut pos = 0;
        if src.as_bytes().starts_with(&[0xEF, 0xBB, 0xBF]) {
            pos = 3;
        }
        Self { src, bytes: src.as_bytes(), pos }
    }

    fn parse(mut self) -> Result<JsonValue, String> {
        self.skip_ws();
        let val = self.parse_value(0)?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(format!("trailing bytes at offset {}", self.pos));
        }
        Ok(val)
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n') {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth limit exceeded".to_string());
        }
        self.skip_ws();
        let start = self.pos as u32;
        let b = self.peek().ok_or_else(|| "unexpected end of JSON".to_string())?;
        match b {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => {
                let (s, span) = self.parse_string()?;
                Ok(JsonValue { span, kind: JsonKind::Str(s) })
            }
            b't' => {
                self.expect_bytes(b"true")?;
                Ok(JsonValue { span: JsonSpan { start, end: self.pos as u32 }, kind: JsonKind::Bool })
            }
            b'f' => {
                self.expect_bytes(b"false")?;
                Ok(JsonValue { span: JsonSpan { start, end: self.pos as u32 }, kind: JsonKind::Bool })
            }
            b'n' => {
                self.expect_bytes(b"null")?;
                Ok(JsonValue { span: JsonSpan { start, end: self.pos as u32 }, kind: JsonKind::Null })
            }
            b'-' | b'0'..=b'9' => {
                self.parse_number()?;
                Ok(JsonValue { span: JsonSpan { start, end: self.pos as u32 }, kind: JsonKind::Number })
            }
            _ => Err(format!("unexpected byte `{}` at offset {}", b as char, self.pos)),
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        let start = self.pos as u32;
        self.pos += 1; // '{'
        self.skip_ws();
        let mut entries = Vec::new();
        let mut seen = BTreeSet::new();
        let mut duplicates = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue { span: JsonSpan { start, end: self.pos as u32 }, kind: JsonKind::Object { entries, duplicates } });
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(format!("expected object key string at offset {}", self.pos));
            }
            let (key, key_span) = self.parse_string()?;
            if !seen.insert(key.clone()) {
                duplicates.push((key.clone(), key_span.clone()));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected `:` after key at offset {}", self.pos));
            }
            self.pos += 1;
            let value = self.parse_value(depth)?;
            entries.push(JsonEntry { key, key_span, value });
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("expected `,` or `}}` at offset {}", self.pos)),
            }
        }
        Ok(JsonValue { span: JsonSpan { start, end: self.pos as u32 }, kind: JsonKind::Object { entries, duplicates } })
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        let start = self.pos as u32;
        self.pos += 1; // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue { span: JsonSpan { start, end: self.pos as u32 }, kind: JsonKind::Array(items) });
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("expected `,` or `]` at offset {}", self.pos)),
            }
        }
        Ok(JsonValue { span: JsonSpan { start, end: self.pos as u32 }, kind: JsonKind::Array(items) })
    }

    fn parse_string(&mut self) -> Result<(String, JsonSpan), String> {
        let start = self.pos as u32;
        self.pos += 1; // '"'
        let mut out = String::new();
        let mut chunk_start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                out.push_str(&self.src[chunk_start..self.pos]);
                self.pos += 1;
                return Ok((out, JsonSpan { start, end: self.pos as u32 }));
            }
            if b == b'\\' {
                out.push_str(&self.src[chunk_start..self.pos]);
                self.pos += 1;
                let esc = self.peek().ok_or_else(|| "unterminated string escape".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                return Err("unpaired high surrogate in JSON string".to_string());
                            }
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err("invalid low surrogate in JSON string".to_string());
                            }
                            let combined = 0x10000 + (((u32::from(code) - 0xD800) << 10) | (u32::from(low) - 0xDC00));
                            let ch = char::from_u32(combined).ok_or_else(|| "invalid unicode scalar".to_string())?;
                            out.push(ch);
                        } else {
                            let ch = char::from_u32(u32::from(code)).ok_or_else(|| "invalid unicode scalar".to_string())?;
                            out.push(ch);
                        }
                    }
                    _ => return Err(format!("invalid escape `\\{}` at offset {}", esc as char, self.pos)),
                }
                chunk_start = self.pos;
            } else if b < 0x20 {
                return Err(format!("unescaped control byte in string at offset {}", self.pos));
            } else {
                self.pos += 1;
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let slice = self.src.get(self.pos..self.pos + 4).ok_or_else(|| "truncated \\u escape".to_string())?;
        let val = u16::from_str_radix(slice, 16).map_err(|_| format!("invalid hex escape `{slice}`"))?;
        self.pos += 4;
        Ok(val)
    }

    fn parse_number(&mut self) -> Result<(), String> {
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid number at offset {}", self.pos)),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid fraction at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid exponent at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(())
    }

    fn expect_bytes(&mut self, expected: &[u8]) -> Result<(), String> {
        if self.bytes.get(self.pos..self.pos + expected.len()) == Some(expected) {
            self.pos += expected.len();
            Ok(())
        } else {
            Err(format!("unexpected token at offset {}", self.pos))
        }
    }
}

// ---------------------------------------------------------------------------
// Manifest Lowering (`package.json#exports`)
// ---------------------------------------------------------------------------

fn parse_manifest(path: &str, text: &str) -> ManifestIr {
    let lines = LineIndex::new(text);
    let package_dir = workspace::parent(path).to_string();
    let digest = digest_text(text);
    let fallback_name = if package_dir.is_empty() { path.to_string() } else { package_dir.clone() };

    let parsed = match JsonParser::new(text).parse() {
        Ok(v) => v,
        Err(reason) => {
            let site = make_site_offsets(path, text, &lines, 0, text.len().min(64) as u32, "package.json parse error");
            return ManifestIr {
                manifest_path: path.to_string(),
                package_dir,
                package_name: fallback_name,
                digest,
                exports_site: None,
                subpaths: Vec::new(),
                subpaths_exceeded: None,
                has_conditional_exports: false,
                manifest_unknowns: vec![(format!("invalid JSON in `{path}`: {reason}"), site)],
            };
        }
    };

    let JsonKind::Object { entries, duplicates } = parsed.kind else {
        return ManifestIr {
            manifest_path: path.to_string(),
            package_dir,
            package_name: fallback_name,
            digest,
            exports_site: None,
            subpaths: Vec::new(),
            subpaths_exceeded: None,
            has_conditional_exports: false,
            manifest_unknowns: Vec::new(),
        };
    };

    let mut package_name = fallback_name;
    let mut exports_entry: Option<&JsonEntry> = None;
    let mut manifest_unknowns = Vec::new();

    for (dup_key, dup_span) in &duplicates {
        if dup_key == "exports" {
            let site = make_site_offsets(path, text, &lines, dup_span.start, dup_span.end, "duplicate `exports` key");
            manifest_unknowns.push(("duplicate top-level `exports` key in package.json".to_string(), site));
        }
    }

    for entry in &entries {
        if entry.key == "name"
            && let JsonKind::Str(ref s) = entry.value.kind
            && !s.is_empty()
        {
            package_name = s.clone();
        }
        if entry.key == "exports" && exports_entry.is_none() {
            exports_entry = Some(entry);
        }
    }

    let Some(exp_entry) = exports_entry else {
        return ManifestIr {
            manifest_path: path.to_string(),
            package_dir,
            package_name,
            digest,
            exports_site: None,
            subpaths: Vec::new(),
            subpaths_exceeded: None,
            has_conditional_exports: false,
            manifest_unknowns,
        };
    };

    let exports_site =
        Some(make_site_offsets(path, text, &lines, exp_entry.key_span.start, exp_entry.value.span.end, "package.json#exports"));
    let mut subpaths = Vec::new();
    let mut subpaths_exceeded = None;

    match &exp_entry.value.kind {
        JsonKind::Str(_) | JsonKind::Null => {}
        JsonKind::Array(_) => {
            let tree = lower_json_tree(&exp_entry.value, path, text, &lines, 0, &mut manifest_unknowns);
            let subpath_site = make_site_offsets(path, text, &lines, exp_entry.value.span.start, exp_entry.value.span.end, "exports `.`");
            subpaths.push(SubpathExportIr { subpath: ".".to_string(), subpath_site, is_pattern: false, tree });
        }
        JsonKind::Object { entries: exp_entries, duplicates: exp_dups } => {
            for (dup_key, dup_span) in exp_dups {
                let site = make_site_offsets(path, text, &lines, dup_span.start, dup_span.end, format!("duplicate key `{dup_key}`"));
                manifest_unknowns.push((format!("duplicate key `{dup_key}` in JSON `exports` object"), site));
            }
            let any_dot = exp_entries.iter().any(|e| e.key.starts_with('.'));
            let any_non_dot = exp_entries.iter().any(|e| !e.key.starts_with('.'));
            if any_dot && any_non_dot {
                let site = make_site_offsets(
                    path,
                    text,
                    &lines,
                    exp_entry.value.span.start,
                    exp_entry.value.span.end,
                    "mixed subpath and condition keys",
                );
                manifest_unknowns.push(("`exports` object mixes `.` subpath keys and condition keys".to_string(), site));
            } else if any_dot {
                if exp_entries.len() > MAX_SUBPATHS {
                    subpaths_exceeded = Some(exp_entries.len());
                } else {
                    for sub in exp_entries {
                        let subpath_site =
                            make_site_offsets(path, text, &lines, sub.key_span.start, sub.value.span.end, format!("export `{}`", sub.key));
                        let tree = lower_json_tree(&sub.value, path, text, &lines, 0, &mut manifest_unknowns);
                        subpaths.push(SubpathExportIr { subpath: sub.key.clone(), subpath_site, is_pattern: sub.key.contains('*'), tree });
                    }
                }
            } else if !exp_entries.is_empty() {
                // Shorthand root conditional exports object: `{ "import": ..., "require": ... }`.
                let subpath_site =
                    make_site_offsets(path, text, &lines, exp_entry.value.span.start, exp_entry.value.span.end, "export `.`");
                let tree = lower_json_tree(&exp_entry.value, path, text, &lines, 0, &mut manifest_unknowns);
                subpaths.push(SubpathExportIr { subpath: ".".to_string(), subpath_site, is_pattern: false, tree });
            }
        }
        JsonKind::Bool | JsonKind::Number => {
            let site =
                make_site_offsets(path, text, &lines, exp_entry.value.span.start, exp_entry.value.span.end, "unsupported exports value");
            manifest_unknowns.push(("unsupported non-object `exports` value in package.json".to_string(), site));
        }
    }

    let has_conditional_exports = subpaths.iter().any(|s| tree_has_conditions(&s.tree));
    ManifestIr {
        manifest_path: path.to_string(),
        package_dir,
        package_name,
        digest,
        exports_site,
        subpaths,
        subpaths_exceeded,
        has_conditional_exports,
        manifest_unknowns,
    }
}

fn lower_json_tree(
    val: &JsonValue,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    depth: usize,
    unknowns: &mut Vec<(String, ExportSite)>,
) -> ExportTree {
    if depth > MAX_NESTING {
        let site = make_site_offsets(path, text, lines, val.span.start, val.span.end, "export nesting bound");
        let reason = format!("export condition nesting depth exceeds bound of {MAX_NESTING}");
        unknowns.push((reason.clone(), site.clone()));
        return ExportTree::Unmodeled { reason, site };
    }
    match &val.kind {
        JsonKind::Str(s) => {
            let site = make_site_offsets(path, text, lines, val.span.start, val.span.end, format!("target `{s}`"));
            ExportTree::Target { value: s.clone(), site }
        }
        JsonKind::Null => {
            let site = make_site_offsets(path, text, lines, val.span.start, val.span.end, "null block");
            ExportTree::Null { site }
        }
        JsonKind::Array(items) => {
            let site = make_site_offsets(path, text, lines, val.span.start, val.span.end, "fallback array");
            let lowered = items.iter().map(|it| lower_json_tree(it, path, text, lines, depth + 1, unknowns)).collect();
            ExportTree::Array { items: lowered, site }
        }
        JsonKind::Object { entries, duplicates } => {
            let site = make_site_offsets(path, text, lines, val.span.start, val.span.end, "condition object");
            if let Some((dup_key, dup_span)) = duplicates.first() {
                let dup_site = make_site_offsets(path, text, lines, dup_span.start, dup_span.end, format!("duplicate key `{dup_key}`"));
                let reason = format!("duplicate key `{dup_key}` in JSON conditional exports object");
                unknowns.push((reason.clone(), dup_site.clone()));
                return ExportTree::Unmodeled { reason, site: dup_site };
            }
            let branches = entries
                .iter()
                .map(|entry| {
                    let key_site = make_site_offsets(
                        path,
                        text,
                        lines,
                        entry.key_span.start,
                        entry.value.span.end,
                        format!("condition `{}`", entry.key),
                    );
                    let value = lower_json_tree(&entry.value, path, text, lines, depth + 1, unknowns);
                    CondBranch { key: entry.key.clone(), key_site, value }
                })
                .collect();
            ExportTree::Conditions { entries: branches, site }
        }
        JsonKind::Bool | JsonKind::Number => {
            let site = make_site_offsets(path, text, lines, val.span.start, val.span.end, "invalid export leaf");
            let reason = "unsupported boolean/number value in JSON conditional exports".to_string();
            unknowns.push((reason.clone(), site.clone()));
            ExportTree::Unmodeled { reason, site }
        }
    }
}

fn tree_has_conditions(tree: &ExportTree) -> bool {
    match tree {
        ExportTree::Conditions { entries, .. } => !entries.is_empty(),
        ExportTree::Array { items, .. } => items.iter().any(tree_has_conditions),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Build Config / Hook Link Extraction (Oxc)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum ImportRef {
    Named { specifier: String, export_name: String },
    Default { specifier: String },
    Namespace { specifier: String },
}

#[derive(Debug, Clone)]
enum EntryArrayEval {
    Known(Vec<String>),
    Unmodeled(String),
}

enum RawHookTarget {
    Resolved { gen_path: String, export_name: String },
    Unresolved { specifier: String },
}

struct RawHookLink {
    hook_site: ExportSite,
    target: RawHookTarget,
    entry_list: Option<Vec<String>>,
    entry_list_unknown: Option<String>,
    build_entry_mismatch: Option<String>,
    from_build_hook: bool,
}

fn extract_config_links(path: &str, text: &str, _manifest_path: &str, snapshot_texts: &BTreeMap<String, &str>) -> Vec<RawHookLink> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);

    // Collect relative imports and local string-array bindings.
    let mut imports: BTreeMap<String, ImportRef> = BTreeMap::new();
    let mut local_arrays: BTreeMap<String, EntryArrayEval> = BTreeMap::new();
    let mut local_fns: BTreeSet<String> = BTreeSet::new();

    for stmt in &parsed.program.body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                let Some(spec) = imp.source.value.as_str() else { continue };
                if !spec.starts_with("./") && !spec.starts_with("../") {
                    continue;
                }
                if let Some(specs) = &imp.specifiers {
                    for s in specs {
                        match s {
                            ImportDeclarationSpecifier::ImportSpecifier(named) => {
                                imports.insert(
                                    named.local.name.to_string(),
                                    ImportRef::Named {
                                        specifier: spec.to_string(),
                                        export_name: named.imported.name().as_str().to_string(),
                                    },
                                );
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                imports.insert(def.local.name.to_string(), ImportRef::Default { specifier: spec.to_string() });
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                                imports.insert(ns.local.name.to_string(), ImportRef::Namespace { specifier: spec.to_string() });
                            }
                        }
                    }
                }
            }
            Statement::VariableDeclaration(var) => {
                collect_local_array_decls(var, &mut local_arrays, &mut local_fns);
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::VariableDeclaration(var) = &exp.declaration {
                    collect_local_array_decls(var, &mut local_arrays, &mut local_fns);
                } else if let Declaration::FunctionDeclaration(f) = &exp.declaration
                    && let Some(id) = &f.id
                {
                    local_fns.insert(id.name.to_string());
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    local_fns.insert(id.name.to_string());
                }
            }
            _ => {}
        }
    }

    let mut walker = HookWalkCtx {
        path,
        text,
        lines: &lines,
        imports: &imports,
        local_arrays: &local_arrays,
        local_fns: &local_fns,
        snapshot_texts,
        seen_sites: BTreeSet::new(),
        out: Vec::new(),
    };
    for stmt in &parsed.program.body {
        walker.walk_stmt(stmt, None, false);
    }
    walker.out
}

fn collect_local_array_decls(
    var: &VariableDeclaration<'_>,
    local_arrays: &mut BTreeMap<String, EntryArrayEval>,
    local_fns: &mut BTreeSet<String>,
) {
    for decl in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let Some(init) = &decl.init else { continue };
        let unwrapped = unwrap_expr(init);
        match unwrapped {
            Expression::ArrayExpression(_) => {
                let eval = eval_string_array(unwrapped, local_arrays, 0);
                local_arrays.insert(id.name.to_string(), eval);
            }
            Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {
                local_fns.insert(id.name.to_string());
            }
            _ => {}
        }
    }
}

fn eval_string_array(expr: &Expression<'_>, local_arrays: &BTreeMap<String, EntryArrayEval>, depth: usize) -> EntryArrayEval {
    if depth > MAX_LOCAL_RESOLVE_DEPTH {
        return EntryArrayEval::Unmodeled("entry list resolution depth exceeded".to_string());
    }
    match unwrap_expr(expr) {
        Expression::ArrayExpression(arr) => {
            let mut items = Vec::new();
            for elem in &arr.elements {
                match elem {
                    oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) => {
                        match eval_string_array(&sp.argument, local_arrays, depth + 1) {
                            EntryArrayEval::Known(sub) => items.extend(sub),
                            EntryArrayEval::Unmodeled(r) => return EntryArrayEval::Unmodeled(r),
                        }
                    }
                    oxc_ast::ast::ArrayExpressionElement::Elision(_) => {
                        return EntryArrayEval::Unmodeled("elided element in build entry array".to_string());
                    }
                    _ => {
                        if let Some(el_expr) = elem.as_expression() {
                            if let Some(s) = eval_static_string(el_expr) {
                                items.push(s);
                            } else {
                                return EntryArrayEval::Unmodeled("non-literal entry element in build entry array".to_string());
                            }
                        } else {
                            return EntryArrayEval::Unmodeled("unsupported entry element in build entry array".to_string());
                        }
                    }
                }
            }
            EntryArrayEval::Known(items)
        }
        Expression::Identifier(id) => local_arrays
            .get(id.name.as_str())
            .cloned()
            .unwrap_or_else(|| EntryArrayEval::Unmodeled(format!("unresolved entry binding `{}`", id.name))),
        _ => EntryArrayEval::Unmodeled("non-array entry argument in build hook".to_string()),
    }
}

struct HookWalkCtx<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    imports: &'a BTreeMap<String, ImportRef>,
    local_arrays: &'a BTreeMap<String, EntryArrayEval>,
    local_fns: &'a BTreeSet<String>,
    snapshot_texts: &'a BTreeMap<String, &'a str>,
    seen_sites: BTreeSet<(u32, u32)>,
    out: Vec<RawHookLink>,
}

impl<'a> HookWalkCtx<'a> {
    fn walk_stmt(&mut self, stmt: &Statement<'_>, config_entry: Option<&EntryArrayEval>, in_build_hook: bool) {
        match stmt {
            Statement::ExpressionStatement(e) => self.walk_expr(&e.expression, config_entry, in_build_hook),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.walk_expr(arg, config_entry, in_build_hook);
                }
            }
            Statement::BlockStatement(b) => {
                for s in &b.body {
                    self.walk_stmt(s, config_entry, in_build_hook);
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        self.walk_expr(init, config_entry, in_build_hook);
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        for s in &body.statements {
                            self.walk_stmt(s, config_entry, in_build_hook);
                        }
                    }
                }
                kind => {
                    if let Some(expr) = kind.as_expression() {
                        self.walk_expr(expr, config_entry, in_build_hook);
                    }
                }
            },
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let Some(init) = &d.init {
                            self.walk_expr(init, config_entry, in_build_hook);
                        }
                    }
                }
                Declaration::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        for s in &body.statements {
                            self.walk_stmt(s, config_entry, in_build_hook);
                        }
                    }
                }
                _ => {}
            },
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        self.walk_stmt(s, config_entry, in_build_hook);
                    }
                }
            }
            Statement::IfStatement(i) => {
                self.walk_stmt(&i.consequent, config_entry, in_build_hook);
                if let Some(alt) = &i.alternate {
                    self.walk_stmt(alt, config_entry, in_build_hook);
                }
            }
            _ => {}
        }
    }

    fn walk_expr(&mut self, expr: &Expression<'_>, config_entry: Option<&EntryArrayEval>, in_build_hook: bool) {
        match unwrap_expr(expr) {
            Expression::AwaitExpression(a) => self.walk_expr(&a.argument, config_entry, in_build_hook),
            Expression::ObjectExpression(obj) => {
                let obj_entry = find_config_entry_in_object(obj, self.local_arrays);
                let effective_entry = obj_entry.as_ref().or(config_entry);
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => {
                            let prop_name = static_prop_key_name(&p.key);
                            let child_hook = in_build_hook
                                || prop_name.as_deref().is_some_and(|n| BUILD_HOOK_NAMES.contains(&n))
                                || (obj_entry.is_some()
                                    && matches!(
                                        unwrap_expr(&p.value),
                                        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)
                                    ));
                            self.walk_expr(&p.value, effective_entry, child_hook);
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            let prop_name = static_prop_key_name(&m.key);
                            let child_hook =
                                in_build_hook || prop_name.as_deref().is_some_and(|n| BUILD_HOOK_NAMES.contains(&n)) || obj_entry.is_some();
                            if let Some(body) = &m.value.body {
                                for s in &body.statements {
                                    self.walk_stmt(s, effective_entry, child_hook);
                                }
                            }
                        }
                        ObjectPropertyKind::SpreadProperty(sp) => self.walk_expr(&sp.argument, effective_entry, in_build_hook),
                    }
                }
            }
            Expression::ArrayExpression(arr) => {
                for elem in &arr.elements {
                    if let Some(el_expr) = elem.as_expression() {
                        self.walk_expr(el_expr, config_entry, in_build_hook);
                    }
                }
            }
            Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
                ArrowFunctionBody::FunctionBody(body) => {
                    for s in &body.statements {
                        self.walk_stmt(s, config_entry, in_build_hook);
                    }
                }
                expr_body => {
                    if let Some(expr) = expr_body.as_expression() {
                        self.walk_expr(expr, config_entry, in_build_hook);
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        self.walk_stmt(s, config_entry, in_build_hook);
                    }
                }
            }
            Expression::CallExpression(call) => {
                if let Some(raw_link) = self.try_extract_hook_call(call, config_entry, in_build_hook)
                    && self.seen_sites.insert((call.span.start, call.span.end))
                {
                    self.out.push(raw_link);
                }
                for arg in &call.arguments {
                    if let Some(arg_expr) = arg.as_expression() {
                        self.walk_expr(arg_expr, config_entry, in_build_hook);
                    }
                }
            }
            Expression::ConditionalExpression(c) => {
                self.walk_expr(&c.consequent, config_entry, in_build_hook);
                self.walk_expr(&c.alternate, config_entry, in_build_hook);
            }
            Expression::LogicalExpression(l) => {
                self.walk_expr(&l.left, config_entry, in_build_hook);
                self.walk_expr(&l.right, config_entry, in_build_hook);
            }
            _ => {}
        }
    }

    fn try_extract_hook_call(
        &self,
        call: &CallExpression<'_>,
        config_entry: Option<&EntryArrayEval>,
        in_build_hook: bool,
    ) -> Option<RawHookLink> {
        let target = match unwrap_expr(&call.callee) {
            Expression::Identifier(id) => {
                if let Some(imp) = self.imports.get(id.name.as_str()) {
                    match imp {
                        ImportRef::Named { specifier, export_name } => {
                            match resolve_relative_module(self.path, specifier, self.snapshot_texts) {
                                Some(gen_path) => RawHookTarget::Resolved { gen_path, export_name: export_name.clone() },
                                None if in_build_hook => RawHookTarget::Unresolved { specifier: specifier.clone() },
                                None => return None,
                            }
                        }
                        ImportRef::Default { specifier } => match resolve_relative_module(self.path, specifier, self.snapshot_texts) {
                            Some(gen_path) => RawHookTarget::Resolved { gen_path, export_name: "default".to_string() },
                            None if in_build_hook => RawHookTarget::Unresolved { specifier: specifier.clone() },
                            None => return None,
                        },
                        ImportRef::Namespace { .. } => return None,
                    }
                } else if self.local_fns.contains(id.name.as_str()) {
                    RawHookTarget::Resolved { gen_path: self.path.to_string(), export_name: id.name.to_string() }
                } else {
                    return None;
                }
            }
            Expression::StaticMemberExpression(mem) => {
                let Expression::Identifier(obj_id) = unwrap_expr(&mem.object) else { return None };
                let Some(ImportRef::Namespace { specifier }) = self.imports.get(obj_id.name.as_str()) else { return None };
                match resolve_relative_module(self.path, specifier, self.snapshot_texts) {
                    Some(gen_path) => RawHookTarget::Resolved { gen_path, export_name: mem.property.name.to_string() },
                    None if in_build_hook => RawHookTarget::Unresolved { specifier: specifier.clone() },
                    None => return None,
                }
            }
            _ => return None,
        };

        let arg_eval = call.arguments.first().and_then(|arg| match arg {
            Argument::SpreadElement(_) => Some(EntryArrayEval::Unmodeled("spread argument passed to generator hook".to_string())),
            _ => arg.as_expression().map(|e| eval_string_array(e, self.local_arrays, 0)),
        });

        let (entry_list, entry_list_unknown) = match arg_eval {
            Some(EntryArrayEval::Known(list)) => (Some(list), None),
            Some(EntryArrayEval::Unmodeled(reason)) => (None, Some(reason)),
            None => (None, None),
        };

        let build_entry_mismatch = match (config_entry, &entry_list) {
            (Some(EntryArrayEval::Known(cfg_list)), Some(hook_list)) if cfg_list != hook_list => Some(format!(
                "build config `entry` list ({} entries) differs from generator hook argument ({} entries)",
                cfg_list.len(),
                hook_list.len()
            )),
            (Some(EntryArrayEval::Unmodeled(reason)), _) => Some(reason.clone()),
            _ => None,
        };

        let hook_site = make_site(self.path, self.text, self.lines, call.span, "build hook call");
        Some(RawHookLink { hook_site, target, entry_list, entry_list_unknown, build_entry_mismatch, from_build_hook: in_build_hook })
    }
}

fn find_config_entry_in_object(obj: &ObjectExpression<'_>, local_arrays: &BTreeMap<String, EntryArrayEval>) -> Option<EntryArrayEval> {
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        let Some(name) = static_prop_key_name(&p.key) else { continue };
        if BUILD_ENTRY_NAMES.contains(&name.as_str()) {
            return Some(eval_string_array(&p.value, local_arrays, 0));
        }
    }
    None
}

fn resolve_relative_module(from_file: &str, specifier: &str, snapshot_texts: &BTreeMap<String, &str>) -> Option<String> {
    let base = workspace::join(workspace::parent(from_file), specifier)?;
    if snapshot_texts.contains_key(&base) {
        return Some(base);
    }
    // TypeScript ESM imports often write `.js` / `.mjs` / `.cjs` pointing to `.ts` / `.mts` / `.cts`.
    for (from_ext, to_exts) in
        [(".js", &[".ts", ".tsx", ".mts", ".js"][..]), (".mjs", &[".mts", ".ts", ".mjs"][..]), (".cjs", &[".cts", ".ts", ".cjs"][..])]
    {
        if let Some(stem) = base.strip_suffix(from_ext) {
            for ext in to_exts {
                let candidate = format!("{stem}{ext}");
                if snapshot_texts.contains_key(&candidate) {
                    return Some(candidate);
                }
            }
        }
    }
    for suffix in [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", "/index.ts", "/index.tsx", "/index.mts", "/index.js"] {
        let candidate = format!("{base}{suffix}");
        if snapshot_texts.contains_key(&candidate) {
            return Some(candidate);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Generator Script Template Extraction (Oxc)
// ---------------------------------------------------------------------------

enum GeneratorExtractOutcome {
    Extracted(Box<GeneratorIr>),
    MissingExport,
    NotExportWriter,
}

fn extract_generator_fn(path: &str, text: &str, export_name: &str) -> GeneratorExtractOutcome {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return GeneratorExtractOutcome::MissingExport;
    }
    let lines = LineIndex::new(text);

    let mut export_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut module_consts: BTreeMap<String, &Expression<'_>> = BTreeMap::new();

    for stmt in &parsed.program.body {
        match stmt {
            Statement::VariableDeclaration(var) => collect_const_exprs(var, &mut module_consts),
            Statement::ExportDeclaration(exp) => {
                if let Declaration::VariableDeclaration(var) = &exp.declaration {
                    collect_const_exprs(var, &mut module_consts);
                    for decl in &var.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &decl.id {
                            export_aliases.insert(id.name.to_string(), id.name.to_string());
                        }
                    }
                } else if let Declaration::FunctionDeclaration(f) = &exp.declaration
                    && let Some(id) = &f.id
                {
                    export_aliases.insert(id.name.to_string(), id.name.to_string());
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    export_aliases.insert(spec.exported.name().as_str().to_string(), spec.local.name().as_str().to_string());
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        export_aliases.insert("default".to_string(), id.name.to_string());
                    }
                }
                ExportDefaultDeclarationKind::Identifier(id) => {
                    export_aliases.insert("default".to_string(), id.name.to_string());
                }
                _ => {}
            },
            _ => {}
        }
    }

    let target_local = export_aliases.get(export_name).cloned().unwrap_or_else(|| export_name.to_string());

    let mut found_body: Option<(&FunctionBody<'_>, Span)> = None;
    let mut found_arrow_expr: Option<(&Expression<'_>, Span)> = None;

    for stmt in &parsed.program.body {
        match stmt {
            Statement::FunctionDeclaration(f) if f.id.as_ref().is_some_and(|id| id.name.as_str() == target_local) => {
                if let Some(body) = &f.body {
                    found_body = Some((body, f.span));
                    break;
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) if f.id.as_ref().is_some_and(|id| id.name.as_str() == target_local) => {
                    if let Some(body) = &f.body {
                        found_body = Some((body, f.span));
                        break;
                    }
                }
                Declaration::VariableDeclaration(var) => {
                    if let Some((body, arrow_expr, span)) = find_var_fn_body(var, &target_local) {
                        found_body = body.map(|b| (b, span));
                        found_arrow_expr = arrow_expr.map(|e| (e, span));
                        if found_body.is_some() || found_arrow_expr.is_some() {
                            break;
                        }
                    }
                }
                _ => {}
            },
            Statement::VariableDeclaration(var) => {
                if let Some((body, arrow_expr, span)) = find_var_fn_body(var, &target_local) {
                    found_body = body.map(|b| (b, span));
                    found_arrow_expr = arrow_expr.map(|e| (e, span));
                    if found_body.is_some() || found_arrow_expr.is_some() {
                        break;
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) if export_name == "default" => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        found_body = Some((body, f.span));
                        break;
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
                    match &arrow.body {
                        ArrowFunctionBody::FunctionBody(body) => {
                            found_body = Some((body, arrow.span));
                        }
                        expr_body => {
                            if let Some(expr) = expr_body.as_expression() {
                                found_arrow_expr = Some((expr, arrow.span));
                            }
                        }
                    }
                    break;
                }
                ExportDefaultDeclarationKind::FunctionExpression(f) => {
                    if let Some(body) = &f.body {
                        found_body = Some((body, f.span));
                        break;
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    if found_body.is_none() && found_arrow_expr.is_none() {
        return GeneratorExtractOutcome::MissingExport;
    }

    let mut ctx = GenWalkCtx {
        path,
        text,
        lines: &lines,
        consts: module_consts,
        exports_aliases: BTreeSet::new(),
        templates: Vec::new(),
        root_entry: None,
        unknown_reasons: Vec::new(),
        touched_exports: false,
    };

    let fn_span = if let Some((body, span)) = found_body {
        collect_fn_locals(body, &mut ctx.consts, &mut ctx.exports_aliases);
        for s in &body.statements {
            ctx.walk_stmt(s);
        }
        span
    } else if let Some((expr, span)) = found_arrow_expr {
        ctx.walk_expr(expr);
        span
    } else {
        return GeneratorExtractOutcome::MissingExport;
    };

    if !ctx.touched_exports && ctx.templates.is_empty() && ctx.unknown_reasons.is_empty() {
        return GeneratorExtractOutcome::NotExportWriter;
    }

    let fn_site = make_site(path, text, &lines, fn_span, format!("generator `{export_name}`"));
    GeneratorExtractOutcome::Extracted(Box::new(GeneratorIr {
        path: path.to_string(),
        fn_name: export_name.to_string(),
        fn_site,
        digest: digest_text(text),
        templates: ctx.templates,
        root_entry: ctx.root_entry,
        unknown_reasons: ctx.unknown_reasons,
    }))
}

fn find_var_fn_body<'a>(
    var: &'a VariableDeclaration<'a>,
    target: &str,
) -> Option<(Option<&'a FunctionBody<'a>>, Option<&'a Expression<'a>>, Span)> {
    for decl in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        if id.name.as_str() != target {
            continue;
        }
        let init = decl.init.as_ref()?;
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
                ArrowFunctionBody::FunctionBody(body) => return Some((Some(body), None, arrow.span)),
                expr_body => {
                    if let Some(expr) = expr_body.as_expression() {
                        return Some((None, Some(expr), arrow.span));
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                return Some((f.body.as_deref(), None, f.span));
            }
            _ => {}
        }
    }
    None
}

fn collect_const_exprs<'a>(var: &'a VariableDeclaration<'a>, map: &mut BTreeMap<String, &'a Expression<'a>>) {
    for decl in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        if let Some(init) = &decl.init {
            map.insert(id.name.to_string(), init);
        }
    }
}

fn collect_fn_locals<'a>(
    body: &'a FunctionBody<'a>,
    consts: &mut BTreeMap<String, &'a Expression<'a>>,
    exports_aliases: &mut BTreeSet<String>,
) {
    for stmt in &body.statements {
        collect_stmt_locals(stmt, consts, exports_aliases);
    }
}

fn collect_stmt_locals<'a>(
    stmt: &'a Statement<'a>,
    consts: &mut BTreeMap<String, &'a Expression<'a>>,
    exports_aliases: &mut BTreeSet<String>,
) {
    match stmt {
        Statement::VariableDeclaration(var) => {
            collect_const_exprs(var, consts);
            for decl in &var.declarations {
                let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                let Some(init) = &decl.init else { continue };
                if is_exports_member_expr(init) {
                    exports_aliases.insert(id.name.to_string());
                } else if let Expression::AssignmentExpression(assign) = unwrap_expr(init)
                    && is_exports_assign_target(&assign.left)
                {
                    exports_aliases.insert(id.name.to_string());
                }
            }
        }
        Statement::ExpressionStatement(e) => {
            if let Expression::AssignmentExpression(assign) = unwrap_expr(&e.expression)
                && is_exports_assign_target(&assign.left)
                && let Expression::Identifier(rhs_id) = unwrap_expr(&assign.right)
            {
                exports_aliases.insert(rhs_id.name.to_string());
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_stmt_locals(s, consts, exports_aliases);
            }
        }
        Statement::IfStatement(i) => {
            collect_stmt_locals(&i.consequent, consts, exports_aliases);
            if let Some(alt) = &i.alternate {
                collect_stmt_locals(alt, consts, exports_aliases);
            }
        }
        Statement::ForStatement(f) => collect_stmt_locals(&f.body, consts, exports_aliases),
        Statement::ForOfStatement(f) => collect_stmt_locals(&f.body, consts, exports_aliases),
        Statement::ForInStatement(f) => collect_stmt_locals(&f.body, consts, exports_aliases),
        Statement::WhileStatement(w) => collect_stmt_locals(&w.body, consts, exports_aliases),
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                collect_stmt_locals(s, consts, exports_aliases);
            }
        }
        _ => {}
    }
}

struct GenWalkCtx<'a, 'b> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    consts: BTreeMap<String, &'b Expression<'b>>,
    exports_aliases: BTreeSet<String>,
    templates: Vec<GeneratorTemplateIr>,
    root_entry: Option<String>,
    unknown_reasons: Vec<(String, ExportSite)>,
    touched_exports: bool,
}

impl<'a, 'b> GenWalkCtx<'a, 'b> {
    fn walk_stmt(&mut self, stmt: &'b Statement<'b>) {
        match stmt {
            Statement::ExpressionStatement(e) => self.walk_expr(&e.expression),
            Statement::VariableDeclaration(var) => {
                for decl in &var.declarations {
                    if let Some(init) = &decl.init {
                        self.walk_expr(init);
                    }
                }
            }
            Statement::BlockStatement(b) => {
                for s in &b.body {
                    self.walk_stmt(s);
                }
            }
            Statement::IfStatement(i) => {
                self.capture_root_entry_test(&i.test);
                self.walk_expr(&i.test);
                self.walk_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.walk_stmt(alt);
                }
            }
            Statement::ForStatement(f) => {
                if let Some(body_test) = &f.test {
                    self.walk_expr(body_test);
                }
                self.walk_stmt(&f.body);
            }
            Statement::ForOfStatement(f) => {
                self.walk_expr(&f.right);
                self.walk_stmt(&f.body);
            }
            Statement::ForInStatement(f) => {
                self.walk_expr(&f.right);
                self.walk_stmt(&f.body);
            }
            Statement::WhileStatement(w) => {
                self.walk_expr(&w.test);
                self.walk_stmt(&w.body);
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.walk_expr(arg);
                }
            }
            Statement::TryStatement(t) => {
                for s in &t.block.body {
                    self.walk_stmt(s);
                }
                if let Some(h) = &t.handler {
                    for s in &h.body.body {
                        self.walk_stmt(s);
                    }
                }
                if let Some(f) = &t.finalizer {
                    for s in &f.body {
                        self.walk_stmt(s);
                    }
                }
            }
            _ => {}
        }
    }

    fn capture_root_entry_test(&mut self, test: &Expression<'_>) {
        if self.root_entry.is_some() {
            return;
        }
        if let Expression::BinaryExpression(bin) = unwrap_expr(test)
            && matches!(
                bin.operator,
                BinaryOperator::StrictInequality | BinaryOperator::Inequality | BinaryOperator::StrictEquality | BinaryOperator::Equality
            )
            && let Some(lit) = eval_static_string(&bin.right).or_else(|| eval_static_string(&bin.left))
            && (lit.ends_with("index.ts") || lit.ends_with("index.tsx") || lit.ends_with("index.mts") || lit.ends_with("index.js"))
        {
            self.root_entry = Some(lit);
        }
    }

    fn walk_expr(&mut self, expr: &'b Expression<'b>) {
        match unwrap_expr(expr) {
            Expression::AssignmentExpression(assign) if assign.operator == AssignmentOperator::Assign => {
                if is_exports_assign_target(&assign.left) {
                    self.touched_exports = true;
                    self.handle_exports_map_write(&assign.right, assign.span);
                } else if let Some(sub_key) = self.exports_subpath_target(&assign.left) {
                    self.touched_exports = true;
                    self.handle_subpath_write(sub_key, &assign.right, assign.span);
                }
                self.walk_expr(&assign.right);
            }
            Expression::CallExpression(call) => {
                if is_object_assign(&call.callee)
                    && call.arguments.len() >= 2
                    && let Some(first_expr) = call.arguments[0].as_expression()
                    && self.is_exports_or_alias_expr(first_expr)
                {
                    self.touched_exports = true;
                    for arg in call.arguments.iter().skip(1) {
                        if let Some(src) = arg.as_expression() {
                            self.handle_exports_map_write(src, call.span);
                        }
                    }
                }
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::AwaitExpression(a) => self.walk_expr(&a.argument),
            Expression::ArrowFunctionExpression(arrow) => self.walk_arrow_body(&arrow.body),
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        self.walk_stmt(s);
                    }
                }
            }
            Expression::SequenceExpression(seq) => {
                for e in &seq.expressions {
                    self.walk_expr(e);
                }
            }
            Expression::LogicalExpression(l) => {
                self.walk_expr(&l.left);
                self.walk_expr(&l.right);
            }
            Expression::ConditionalExpression(c) => {
                self.walk_expr(&c.consequent);
                self.walk_expr(&c.alternate);
            }
            _ => {}
        }
    }

    fn walk_arrow_body(&mut self, body: &'b ArrowFunctionBody<'b>) {
        match body {
            ArrowFunctionBody::FunctionBody(b) => {
                for s in &b.statements {
                    self.walk_stmt(s);
                }
            }
            expr_body => {
                if let Some(expr) = expr_body.as_expression() {
                    self.walk_expr(expr);
                }
            }
        }
    }

    fn is_exports_or_alias_expr(&self, expr: &Expression<'_>) -> bool {
        if is_exports_member_expr(expr) {
            return true;
        }
        matches!(unwrap_expr(expr), Expression::Identifier(id) if self.exports_aliases.contains(id.name.as_str()))
    }

    fn exports_subpath_target(&self, target: &AssignmentTarget<'_>) -> Option<TemplateSlotKey> {
        match target {
            AssignmentTarget::ComputedMemberExpression(mem) => {
                if !self.is_exports_or_alias_expr(&mem.object) {
                    return None;
                }
                if let Some(lit) = eval_static_string(&mem.expression) {
                    if lit == "." { Some(TemplateSlotKey::Root) } else { Some(TemplateSlotKey::LiteralSubpath(lit)) }
                } else {
                    Some(TemplateSlotKey::DynamicSubpath)
                }
            }
            AssignmentTarget::StaticMemberExpression(mem) => {
                if !self.is_exports_or_alias_expr(&mem.object) {
                    return None;
                }
                Some(TemplateSlotKey::LiteralSubpath(mem.property.name.to_string()))
            }
            _ => None,
        }
    }

    fn handle_exports_map_write(&mut self, rhs: &'b Expression<'b>, assign_span: Span) {
        let resolved = self.resolve_const_expr(rhs, 0);
        let Expression::ObjectExpression(obj) = unwrap_expr(resolved) else {
            if matches!(unwrap_expr(rhs), Expression::Identifier(id) if self.exports_aliases.contains(id.name.as_str())) {
                return;
            }
            let site = make_site(self.path, self.text, self.lines, assign_span, "non-object exports assignment");
            self.unknown_reasons.push(("generator assigns a non-literal expression to `.exports`".to_string(), site));
            return;
        };

        let mut seen_keys = BTreeSet::new();
        let mut has_dot_key = false;
        let mut has_non_dot_key = false;
        for prop in &obj.properties {
            match prop {
                ObjectPropertyKind::SpreadProperty(sp) => {
                    let site = make_site(self.path, self.text, self.lines, sp.span, "spread in exports map");
                    self.unknown_reasons.push(("object spread in generator `.exports` map".to_string(), site));
                    return;
                }
                ObjectPropertyKind::MethodProperty(m) => {
                    let site = make_site(self.path, self.text, self.lines, m.span, "method/getter in exports map");
                    self.unknown_reasons.push(("method or accessor property in generator `.exports` map".to_string(), site));
                    return;
                }
                ObjectPropertyKind::ObjectProperty(p) => {
                    if let Some(k) = static_prop_key_name(&p.key) {
                        if !seen_keys.insert(k.clone()) {
                            let site = make_site(self.path, self.text, self.lines, p.span, format!("duplicate key `{k}`"));
                            self.unknown_reasons.push((format!("duplicate key `{k}` in generator `.exports` map"), site));
                            return;
                        }
                        if k.starts_with('.') {
                            has_dot_key = true;
                        } else {
                            has_non_dot_key = true;
                        }
                    }
                }
            }
        }

        if obj.properties.is_empty() {
            return;
        }

        if has_non_dot_key && !has_dot_key {
            let tree = self.lower_js_tree(resolved, 0);
            let site = make_site(self.path, self.text, self.lines, obj.span, "root export template");
            self.templates.push(GeneratorTemplateIr { slot: TemplateSlotKey::Root, site, tree });
            return;
        }

        for prop in &obj.properties {
            let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
            let slot = match static_prop_key_name(&p.key) {
                Some(k) if k == "." => TemplateSlotKey::Root,
                Some(k) => TemplateSlotKey::LiteralSubpath(k),
                None => TemplateSlotKey::DynamicSubpath,
            };
            let tree = self.lower_js_tree(&p.value, 0);
            if matches!(slot, TemplateSlotKey::LiteralSubpath(_)) && matches!(tree, ExportTree::Target { .. }) {
                continue;
            }
            let label = match &slot {
                TemplateSlotKey::Root => "root `.` template".to_string(),
                TemplateSlotKey::LiteralSubpath(s) => format!("subpath `{s}` template"),
                TemplateSlotKey::DynamicSubpath => "dynamic subpath template".to_string(),
            };
            let site = make_site(self.path, self.text, self.lines, p.span, label);
            self.templates.push(GeneratorTemplateIr { slot, site, tree });
        }
    }

    fn handle_subpath_write(&mut self, slot: TemplateSlotKey, rhs: &'b Expression<'b>, assign_span: Span) {
        let tree = self.lower_js_tree(rhs, 0);
        if matches!(slot, TemplateSlotKey::LiteralSubpath(_)) && matches!(tree, ExportTree::Target { .. }) {
            return;
        }
        let label = match &slot {
            TemplateSlotKey::Root => "root `.` template".to_string(),
            TemplateSlotKey::LiteralSubpath(s) => format!("subpath `{s}` template"),
            TemplateSlotKey::DynamicSubpath => "subpath template".to_string(),
        };
        let site = make_site(self.path, self.text, self.lines, assign_span, label);
        self.templates.push(GeneratorTemplateIr { slot, site, tree });
    }

    fn resolve_const_expr(&self, expr: &'b Expression<'b>, depth: usize) -> &'b Expression<'b> {
        if depth >= MAX_LOCAL_RESOLVE_DEPTH {
            return expr;
        }
        let u = unwrap_expr(expr);
        if let Expression::Identifier(id) = u
            && let Some(bound) = self.consts.get(id.name.as_str())
        {
            return self.resolve_const_expr(bound, depth + 1);
        }
        u
    }

    fn lower_js_tree(&mut self, expr: &'b Expression<'b>, depth: usize) -> ExportTree {
        if depth > MAX_NESTING {
            let site = make_site(self.path, self.text, self.lines, expr.span(), "template nesting bound");
            let reason = format!("generator template nesting depth exceeds bound of {MAX_NESTING}");
            self.unknown_reasons.push((reason.clone(), site.clone()));
            return ExportTree::Unmodeled { reason, site };
        }
        let resolved = self.resolve_const_expr(expr, 0);
        match resolved {
            Expression::StringLiteral(lit) => {
                let val = lit.value.as_str().unwrap_or("").to_string();
                let site = make_site(self.path, self.text, self.lines, lit.span, format!("target `{val}`"));
                ExportTree::Target { value: val, site }
            }
            Expression::TemplateLiteral(tpl) => {
                let mut rendered = String::new();
                for (idx, quasi) in tpl.quasis.iter().enumerate() {
                    rendered.push_str(quasi.value.raw.as_str());
                    if idx < tpl.expressions.len() {
                        rendered.push_str("${...}");
                    }
                }
                let site = make_site(self.path, self.text, self.lines, tpl.span, format!("template `{rendered}`"));
                ExportTree::Target { value: rendered, site }
            }
            Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
                let raw = self.text.get(bin.span.start as usize..bin.span.end as usize).unwrap_or("").trim().to_string();
                let site = make_site(self.path, self.text, self.lines, bin.span, "concatenated target");
                ExportTree::Target { value: raw, site }
            }
            Expression::NullLiteral(n) => {
                let site = make_site(self.path, self.text, self.lines, n.span, "null block");
                ExportTree::Null { site }
            }
            Expression::ArrayExpression(arr) => {
                let site = make_site(self.path, self.text, self.lines, arr.span, "template fallback array");
                let mut items = Vec::new();
                for elem in &arr.elements {
                    match elem {
                        oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) => {
                            let sp_site = make_site(self.path, self.text, self.lines, sp.span, "spread in template array");
                            let reason = "spread element in generator export array".to_string();
                            self.unknown_reasons.push((reason.clone(), sp_site.clone()));
                            return ExportTree::Unmodeled { reason, site: sp_site };
                        }
                        _ => {
                            if let Some(el) = elem.as_expression() {
                                items.push(self.lower_js_tree(el, depth + 1));
                            } else {
                                let reason = "elided element in generator export array".to_string();
                                self.unknown_reasons.push((reason.clone(), site.clone()));
                                return ExportTree::Unmodeled { reason, site };
                            }
                        }
                    }
                }
                ExportTree::Array { items, site }
            }
            Expression::ObjectExpression(obj) => {
                let site = make_site(self.path, self.text, self.lines, obj.span, "template condition object");
                let mut seen = BTreeSet::new();
                let mut entries = Vec::new();
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::SpreadProperty(sp) => {
                            let sp_site = make_site(self.path, self.text, self.lines, sp.span, "spread in generator template");
                            let reason = "object spread in generator export template".to_string();
                            self.unknown_reasons.push((reason.clone(), sp_site.clone()));
                            return ExportTree::Unmodeled { reason, site: sp_site };
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            let m_site = make_site(self.path, self.text, self.lines, m.span, "method/getter in generator template");
                            let reason = "method or accessor property in generator export template".to_string();
                            self.unknown_reasons.push((reason.clone(), m_site.clone()));
                            return ExportTree::Unmodeled { reason, site: m_site };
                        }
                        ObjectPropertyKind::ObjectProperty(p) => {
                            let Some(key) = static_prop_key_name(&p.key) else {
                                let k_site = make_site(self.path, self.text, self.lines, p.span, "computed condition key");
                                let reason = "dynamic computed property key in generator export template".to_string();
                                self.unknown_reasons.push((reason.clone(), k_site.clone()));
                                return ExportTree::Unmodeled { reason, site: k_site };
                            };
                            if !seen.insert(key.clone()) {
                                let d_site = make_site(self.path, self.text, self.lines, p.span, format!("duplicate key `{key}`"));
                                let reason = format!("duplicate key `{key}` in generator export template");
                                self.unknown_reasons.push((reason.clone(), d_site.clone()));
                                return ExportTree::Unmodeled { reason, site: d_site };
                            }
                            let key_site = make_site(self.path, self.text, self.lines, p.span, format!("template `{key}`"));
                            let value = self.lower_js_tree(&p.value, depth + 1);
                            entries.push(CondBranch { key, key_site, value });
                        }
                    }
                }
                ExportTree::Conditions { entries, site }
            }
            other => {
                let site = make_site(self.path, self.text, self.lines, other.span(), "unmodeled template expression");
                let reason = "unmodeled non-literal expression in generator export template".to_string();
                self.unknown_reasons.push((reason.clone(), site.clone()));
                ExportTree::Unmodeled { reason, site }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Oxc AST Helpers
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            _ => return expr,
        }
    }
}

fn eval_static_string(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(lit) => lit.value.as_str().map(str::to_string),
        Expression::TemplateLiteral(tpl) if tpl.expressions.is_empty() => {
            tpl.quasis.first().map(|q| q.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or(q.value.raw.as_str()).to_string())
        }
        _ => None,
    }
}

fn static_prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StaticStringLiteral(lit) => lit.value.as_str().map(str::to_string),
        PropertyKey::StringLiteral(lit) => lit.value.as_str().map(str::to_string),
        _ => key.as_expression().and_then(eval_static_string),
    }
}

fn is_exports_member_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(mem) => mem.property.name.as_str() == "exports",
        Expression::ComputedMemberExpression(mem) => eval_static_string(&mem.expression).as_deref() == Some("exports"),
        _ => false,
    }
}

fn is_exports_assign_target(target: &AssignmentTarget<'_>) -> bool {
    match target {
        AssignmentTarget::StaticMemberExpression(mem) => mem.property.name.as_str() == "exports",
        AssignmentTarget::ComputedMemberExpression(mem) => eval_static_string(&mem.expression).as_deref() == Some("exports"),
        _ => false,
    }
}

fn is_object_assign(callee: &Expression<'_>) -> bool {
    let Expression::StaticMemberExpression(mem) = unwrap_expr(callee) else { return false };
    mem.property.name.as_str() == "assign" && matches!(unwrap_expr(&mem.object), Expression::Identifier(id) if id.name.as_str() == "Object")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_parser_preserves_exact_key_order_and_flags_duplicates() {
        let text = r#"{
  "name": "@demo/pkg",
  "exports": {
    ".": {
      "import": { "default": "./dist/index.mjs", "types": "./dist/index.d.mts" },
      "require": { "types": "./dist/index.d.cts", "default": "./dist/index.cjs" }
    }
  }
}"#;
        let m = parse_manifest("packages/demo/package.json", text);
        assert!(m.manifest_unknowns.is_empty());
        assert_eq!(m.subpaths.len(), 1);
        let ExportTree::Conditions { entries, .. } = &m.subpaths[0].tree else { panic!("expected conditions") };
        assert_eq!(entries[0].key, "import");
        let ExportTree::Conditions { entries: imp, .. } = &entries[0].value else { panic!("expected import") };
        assert_eq!(imp.iter().map(|b| b.key.as_str()).collect::<Vec<_>>(), vec!["default", "types"]);
        let ExportTree::Conditions { entries: req, .. } = &entries[1].value else { panic!("expected require") };
        assert_eq!(req.iter().map(|b| b.key.as_str()).collect::<Vec<_>>(), vec!["types", "default"]);

        let dup_text = r#"{"name":"dup","exports":{".":{"import":{"types":"./a.d.ts","types":"./b.d.ts","default":"./a.js"}}}}"#;
        let dup_m = parse_manifest("packages/dup/package.json", dup_text);
        assert!(!dup_m.manifest_unknowns.is_empty(), "expected duplicate key unknown");
    }
}
