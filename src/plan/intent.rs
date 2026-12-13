#![allow(dead_code, reason = "semantic intention index consumed across semantic fix generators")]

//! Whole-program semantic intention analysis: module runtimes & boundaries, repository
//! conventions, and per-function roles, purity, callsite types, and error conventions.

use crate::finding::Span;
use crate::model::{ArgShape, Effects, FileId, FileKind, FunctionId, Nullability, Program, RepoPath, Throws, TyTag, TypeEvidence};
use crate::rules::module_cycle;
use std::collections::BTreeSet;

/// Target runtime environment inferred from a package's `package.json`.
#[derive(Clone, Debug, Default)]
pub struct RuntimeTarget {
    /// Minimum Node major version parsed from `engines.node` (e.g. `>=20.19` -> `Some(20)`).
    pub node_major: Option<u32>,
    /// True when `exports` targets edge/worker runtimes (`workerd`, `worker`, `edge-light`).
    pub is_edge: bool,
    /// True when `exports` or `browser` targets browsers.
    pub is_browser: bool,
    /// Safe to emit ES2023 immutable array methods (`.toSorted`, `.toReversed`, `.toSpliced`).
    pub supports_es2023_immutable_array: bool,
    /// Safe to emit `Promise.withResolvers()` (Node >= 22).
    pub supports_promise_with_resolvers: bool,
    /// Safe to emit `Object.hasOwn()` (Node >= 16.9).
    pub supports_object_has_own: bool,
    /// Safe to emit `structuredClone()` (Node >= 17).
    pub supports_structured_clone: bool,
}

/// Native helper conventions discovered in the repository itself so generated fixes
/// speak the repo's own idioms instead of foreign boilerplate.
#[derive(Clone, Debug, Default)]
pub struct RepoConventions {
    /// Exported assertion helper (`assert`, `assertUsage`, `invariant`), `(name, path)`.
    pub assert_helper: Option<(String, RepoPath)>,
    /// Exported multi-copy global singleton helper (`getGlobalObject`), `(name, path)`.
    pub global_object_helper: Option<(String, RepoPath)>,
    /// Exported POSIX path normalizer (`toPosixPath`), `(name, path)`.
    pub posix_path_helper: Option<(String, RepoPath)>,
}

/// Semantic intent of one module in the program.
#[derive(Clone, Debug, Default)]
pub struct ModuleIntent {
    pub runtime: RuntimeTarget,
    pub is_root: bool,
    pub is_test: bool,
    pub in_cycle: bool,
    pub importers: Vec<FileId>,
}

/// Broad semantic role of a function in the codebase.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum FunctionRole {
    #[default]
    Command,
    Query,
    AsyncHandler,
    SyncPure,
    EventHandler,
    ReactComponent,
    ReactHook,
    Constructor,
    TestCase,
}

/// Dominant error-handling style observed inside a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum ErrorStyle {
    #[default]
    Unknown,
    Throws,
    Asserts,
    ReturnsNullable,
    ReturnsResult,
    Logs,
}

/// Whole-program semantic intent for one function.
#[derive(Clone, Debug, Default)]
pub struct FunctionIntent {
    pub role: FunctionRole,
    pub error_style: ErrorStyle,
    /// Every call site is inside the analyzed program (`program.frontier.closed[id]`).
    pub closed: bool,
    pub is_async: bool,
    pub is_pure: bool,
    pub can_throw: bool,
    pub has_awaits: bool,
    pub caller_count: usize,
    pub all_callers_async: bool,
    pub all_callers_discard_return: bool,
    /// Concrete TS type synthesized per parameter from closed call sites, when unambiguous.
    pub param_inferred_types: Vec<Option<String>>,
}

/// Precomputed semantic intention index for a `Program`.
#[derive(Clone, Debug, Default)]
pub struct IntentMap {
    pub conventions: RepoConventions,
    pub modules: Vec<ModuleIntent>,
    pub functions: Vec<FunctionIntent>,
}

impl IntentMap {
    pub fn build(program: &Program) -> Self {
        let conventions = discover_conventions(program);
        let modules = build_modules(program);
        let functions = build_functions(program);
        Self { conventions, modules, functions }
    }

    pub fn module(&self, file: FileId) -> &ModuleIntent {
        &self.modules[file]
    }

    pub fn function(&self, id: FunctionId) -> &FunctionIntent {
        &self.functions[id]
    }

    pub fn function_at(&self, program: &Program, file: FileId, span: Span) -> Option<(FunctionId, &FunctionIntent)> {
        let id = program.function_at(&program.files[file].path, span)?;
        self.functions.get(id).map(|intent| (id, intent))
    }

    /// Relative module specifier from `from` to `to`, matching the file/package's extension
    /// convention (`.js`/`.mjs`/`.cjs` under NodeNext/ESM, extensionless otherwise).
    pub fn relative_import(&self, program: &Program, from: FileId, to: &RepoPath) -> String {
        let from_dir = program.files[from].path.as_str().rsplit_once('/').map_or("", |(d, _)| d);
        let from_parts: Vec<&str> = if from_dir.is_empty() { Vec::new() } else { from_dir.split('/').collect() };
        let to_clean = strip_ts_ext(to.as_str());
        let to_parts: Vec<&str> = to_clean.split('/').collect();
        let common = from_parts.iter().zip(&to_parts).take_while(|(a, b)| a == b).count();
        let ups = from_parts.len() - common;
        let mut out = String::new();
        if ups == 0 {
            out.push_str("./");
        } else {
            for _ in 0..ups {
                out.push_str("../");
            }
        }
        out.push_str(&to_parts[common..].join("/"));
        let uses_js_ext = |f: FileId| {
            program.files[f].imports.iter().any(|imp| {
                imp.specifier.starts_with('.')
                    && (imp.specifier.ends_with(".js") || imp.specifier.ends_with(".mjs") || imp.specifier.ends_with(".cjs"))
            })
        };
        let needs_js_ext = uses_js_ext(from)
            || program.files[from].imports.iter().all(|imp| !imp.specifier.starts_with('.'))
                && program.workspace.package_of(&program.files[from].path).is_some_and(|pkg| {
                    program
                        .files
                        .iter()
                        .enumerate()
                        .any(|(fid, f)| program.workspace.package_of(&f.path).is_some_and(|p| p.dir == pkg.dir) && uses_js_ext(fid))
                });
        if needs_js_ext {
            let ext = if to.as_str().ends_with(".mts") || to.as_str().ends_with(".mjs") {
                ".mjs"
            } else if to.as_str().ends_with(".cts") || to.as_str().ends_with(".cjs") {
                ".cjs"
            } else {
                ".js"
            };
            out.push_str(ext);
        }
        out
    }

    /// Relative import to a repo convention helper ONLY when it lives in the same workspace package
    /// and under the same nearest `tsconfig.json` directory (preventing TS6059 `rootDir` errors).
    pub fn convention_import(&self, program: &Program, from: FileId, helper: &(String, RepoPath)) -> Option<(String, String)> {
        let from_path = &program.files[from].path;
        if &helper.1 == from_path {
            return None;
        }
        let same_pkg = program.workspace.package_of(from_path).map(|p| &p.dir) == program.workspace.package_of(&helper.1).map(|p| &p.dir);
        if !same_pkg {
            return None;
        }
        fn tsconfig_dir<'a>(program: &Program, p: &'a RepoPath) -> &'a str {
            let mut cur = p.as_str().rsplit_once('/').map_or("", |(d, _)| d);
            loop {
                let candidate = if cur.is_empty() { "tsconfig.json".to_string() } else { format!("{cur}/tsconfig.json") };
                if program.snapshot.text(&RepoPath::new(&candidate)).is_some() {
                    return cur;
                }
                match cur.rsplit_once('/') {
                    Some((parent, _)) => cur = parent,
                    None => return "",
                }
            }
        }
        if tsconfig_dir(program, from_path) != tsconfig_dir(program, &helper.1) {
            return None;
        }
        Some((helper.0.clone(), self.relative_import(program, from, &helper.1)))
    }
}

fn strip_ts_ext(path: &str) -> &str {
    for ext in [".tsx", ".ts", ".mts", ".cts", ".jsx", ".js", ".mjs", ".cjs"] {
        if let Some(stem) = path.strip_suffix(ext) {
            return stem;
        }
    }
    path
}

fn discover_conventions(program: &Program) -> RepoConventions {
    let mut conv = RepoConventions::default();
    for facts in &program.files {
        if facts.kind != FileKind::Source {
            continue;
        }
        for exp in &facts.exports {
            if exp.type_only {
                continue;
            }
            if conv.assert_helper.is_none() && matches!(exp.name.as_str(), "assert" | "invariant") {
                conv.assert_helper = Some((exp.name.clone(), facts.path.clone()));
            }
            if conv.global_object_helper.is_none() && exp.name == "getGlobalObject" {
                conv.global_object_helper = Some((exp.name.clone(), facts.path.clone()));
            }
            if conv.posix_path_helper.is_none() && exp.name == "toPosixPath" {
                conv.posix_path_helper = Some((exp.name.clone(), facts.path.clone()));
            }
        }
    }
    conv
}

fn parse_min_node_major(engines: &serde_json::Value) -> Option<u32> {
    let raw = engines.get("node")?.as_str()?;
    let mut min_major: Option<u32> = None;
    for token in raw.split(|c: char| c.is_whitespace() || c == '|' || c == ',') {
        let digits: String = token.chars().skip_while(|c| !c.is_ascii_digit()).take_while(|c| c.is_ascii_digit()).collect();
        if let Ok(major) = digits.parse::<u32>()
            && (12..=40).contains(&major)
        {
            min_major = Some(min_major.map_or(major, |cur| cur.min(major)));
        }
    }
    min_major
}

fn has_export_condition(val: &serde_json::Value, names: &[&str]) -> bool {
    match val {
        serde_json::Value::Object(map) => {
            map.iter().any(|(k, v)| names.iter().any(|n| k.eq_ignore_ascii_case(n)) || has_export_condition(v, names))
        }
        serde_json::Value::Array(arr) => arr.iter().any(|v| has_export_condition(v, names)),
        _ => false,
    }
}

pub(crate) fn runtime_for_file(program: &Program, path: &RepoPath) -> RuntimeTarget {
    let pkg = program.workspace.package_of(path);
    let node_major = pkg.and_then(|p| parse_min_node_major(&p.manifest["engines"]));
    let is_edge = pkg.is_some_and(|p| has_export_condition(&p.manifest["exports"], &["workerd", "worker", "edge-light", "edge"]));
    let is_browser = pkg.is_some_and(|p| !p.manifest["browser"].is_null() || has_export_condition(&p.manifest["exports"], &["browser"]));
    RuntimeTarget {
        node_major,
        is_edge,
        is_browser,
        supports_es2023_immutable_array: node_major.is_none_or(|v| v >= 20),
        supports_promise_with_resolvers: node_major.is_none_or(|v| v >= 22),
        supports_object_has_own: node_major.is_none_or(|v| v >= 16),
        supports_structured_clone: node_major.is_none_or(|v| v >= 17),
    }
}

fn build_modules(program: &Program) -> Vec<ModuleIntent> {
    let n = program.files.len();
    let mut importers: Vec<Vec<FileId>> = vec![Vec::new(); n];
    for from in 0..n {
        for (_, to, _) in program.imports.of(from) {
            if !importers[to].contains(&from) {
                importers[to].push(from);
            }
        }
    }
    let edges = &program.runtime_edges;
    let mut in_cycle = vec![false; n];
    for comp in module_cycle::components(edges, |e| e.to) {
        if comp.len() > 1 || edges[comp[0]].iter().any(|e| e.to == comp[0]) {
            for file in comp {
                in_cycle[file] = true;
            }
        }
    }
    (0..n)
        .map(|file| {
            let facts = &program.files[file];
            ModuleIntent {
                runtime: runtime_for_file(program, &facts.path),
                is_root: program.roots.contains(&file),
                is_test: matches!(facts.kind, FileKind::Test | FileKind::Story),
                in_cycle: in_cycle[file],
                importers: std::mem::take(&mut importers[file]),
            }
        })
        .collect()
}

fn build_functions(program: &Program) -> Vec<FunctionIntent> {
    let total = program.calls.functions.len();
    let mut out = Vec::with_capacity(total);
    for id in 0..total {
        let (file, fn_idx) = program.calls.functions[id];
        let facts = &program.files[file];
        let func = &facts.functions[fn_idx];
        let summary = program.summaries.get(id);
        let closed = program.frontier.closed.get(id).copied().unwrap_or(false);
        let callers = program.demand.callers.get(id).map_or(&[][..], Vec::as_slice);
        let all_callers_async = !callers.is_empty() && callers.iter().all(|&(caller, _)| program.function(caller).is_async);
        let all_callers_discard_return = !callers.is_empty()
            && callers.iter().all(|&(caller, call_idx)| program.function(caller).calls.get(call_idx).is_some_and(|c| c.discarded));
        let effects = summary.map_or(Effects::NONE, |s| s.effects);
        let is_pure = effects.is_pure();
        let can_throw = summary.is_some_and(|s| s.throws.may());
        let has_awaits = effects.has(Effects::AWAITS);
        let role = classify_role(facts, fn_idx, func, is_pure);
        let error_style = classify_error_style(func, summary.map(|s| s.throws), effects);
        let param_inferred_types =
            if closed && !callers.is_empty() { infer_param_types(program, func, callers) } else { vec![None; func.params.len()] };
        out.push(FunctionIntent {
            role,
            error_style,
            closed,
            is_async: func.is_async,
            is_pure,
            can_throw,
            has_awaits,
            caller_count: callers.len(),
            all_callers_async,
            all_callers_discard_return,
            param_inferred_types,
        });
    }
    out
}

fn classify_role(facts: &crate::model::FileFacts, fn_idx: usize, func: &crate::model::Function, is_pure: bool) -> FunctionRole {
    if func.test.is_some() || matches!(facts.kind, FileKind::Test) {
        return FunctionRole::TestCase;
    }
    if let Some(comp) = facts.components.iter().find(|c| c.function == fn_idx) {
        return if comp.hook { FunctionRole::ReactHook } else { FunctionRole::ReactComponent };
    }
    if let Some(name) = func.name.as_deref() {
        if name == "constructor" {
            return FunctionRole::Constructor;
        }
        if name.starts_with("use") && name.chars().nth(3).is_some_and(|c| c.is_ascii_uppercase()) {
            return FunctionRole::ReactHook;
        }
        if name.starts_with("on") && name.chars().nth(2).is_some_and(|c| c.is_ascii_uppercase()) {
            return FunctionRole::EventHandler;
        }
        if name.starts_with("handle") && name.chars().nth(6).is_some_and(|c| c.is_ascii_uppercase()) {
            return FunctionRole::EventHandler;
        }
    }
    if func.used_as_value && func.name.is_none() && func.returns.as_deref() == Some("void") {
        return FunctionRole::EventHandler;
    }
    if func.is_async {
        return FunctionRole::AsyncHandler;
    }
    if is_pure {
        return FunctionRole::SyncPure;
    }
    if func.name.as_deref().is_some_and(|n| n.starts_with("get") || n.starts_with("is") || n.starts_with("has") || n.starts_with("find")) {
        return FunctionRole::Query;
    }
    FunctionRole::Command
}

fn classify_error_style(func: &crate::model::Function, throws: Option<Throws>, effects: Effects) -> ErrorStyle {
    if effects.has(Effects::ASSERTS) || func.calls.iter().any(|c| matches!(c.name.as_str(), "assert" | "assertUsage" | "invariant")) {
        return ErrorStyle::Asserts;
    }
    if throws.is_some_and(Throws::may) || effects.has(Effects::THROWS) {
        return ErrorStyle::Throws;
    }
    if let Some(ret) = func.returns.as_deref() {
        if ret.contains("|undefined") || ret.contains("|null") {
            return ErrorStyle::ReturnsNullable;
        }
        if ret.contains("Result<") || ret.contains("ok:") {
            return ErrorStyle::ReturnsResult;
        }
    }
    if func.calls.iter().any(|c| matches!(c.name.as_str(), "error" | "warn") && c.root.as_deref() == Some("console")) {
        return ErrorStyle::Logs;
    }
    ErrorStyle::Unknown
}

fn infer_param_types(program: &Program, func: &crate::model::Function, callers: &[(FunctionId, usize)]) -> Vec<Option<String>> {
    let mut out = vec![None; func.params.len()];
    for (p_idx, param) in func.params.iter().enumerate() {
        if param.rest {
            continue;
        }
        let mut parts: BTreeSet<String> = BTreeSet::new();
        let mut complete = true;
        for &(caller_id, call_idx) in callers {
            let caller = program.function(caller_id);
            let Some(call) = caller.calls.get(call_idx) else {
                complete = false;
                break;
            };
            if call.spreads {
                complete = false;
                break;
            }
            let Some(shape) = call.shapes.get(p_idx) else {
                parts.insert("undefined".to_string());
                continue;
            };
            match shape {
                ArgShape::Undefined => {
                    parts.insert("undefined".to_string());
                }
                ArgShape::Literal(lit) => {
                    if let Some(ty) = literal_primitive_type(lit) {
                        parts.insert(ty.to_string());
                    } else {
                        complete = false;
                        break;
                    }
                }
                ArgShape::Object { keys, open } if !open && !keys.is_empty() && keys.len() <= 6 => {
                    let fields: Vec<String> = keys.iter().map(|k| format!("{k}: unknown")).collect();
                    parts.insert(format!("{{ {} }}", fields.join("; ")));
                }
                _ => {
                    complete = false;
                    break;
                }
            }
        }
        if complete && !parts.is_empty() && parts.len() <= 4 {
            out[p_idx] = Some(parts.into_iter().collect::<Vec<_>>().join(" | "));
        }
    }
    out
}

fn literal_primitive_type(lit: &str) -> Option<&'static str> {
    if lit == "true" || lit == "false" {
        Some("boolean")
    } else if lit == "null" {
        Some("null")
    } else if lit == "undefined" {
        Some("undefined")
    } else if lit.starts_with(['\'', '"', '`']) {
        Some("string")
    } else if lit.ends_with('n') && lit[..lit.len() - 1].chars().all(|c| c.is_ascii_digit() || c == '-' || c == '_') {
        Some("bigint")
    } else if lit.parse::<f64>().is_ok() {
        Some("number")
    } else {
        None
    }
}

/// Format an `OracleType` (`TypeEvidence`) into a conservative TypeScript type string when concrete.
pub fn oracle_type_to_ts(ev: &TypeEvidence) -> Option<String> {
    let (tag, nullability) = ev.declared?;
    let base = match tag {
        TyTag::Bool => "boolean",
        TyTag::Number => "number",
        TyTag::BigInt => "bigint",
        TyTag::String => "string",
        TyTag::Symbol => "symbol",
        TyTag::Null => return Some("null".to_string()),
        TyTag::Undefined => return Some("undefined".to_string()),
        TyTag::Regex => "RegExp",
        TyTag::Date => "Date",
        TyTag::Error => "Error",
        TyTag::Array => "unknown[]",
        TyTag::Map => "Map<unknown, unknown>",
        TyTag::Set => "Set<unknown>",
        TyTag::Promise => "Promise<unknown>",
        TyTag::PlainObject => "Record<string, unknown>",
        _ => return None,
    };
    Some(match nullability {
        Nullability::NonNull => base.to_string(),
        Nullability::NullOnly => format!("{base} | null"),
        Nullability::MaybeUndefined => format!("{base} | undefined"),
        Nullability::Nullable => format!("{base} | null | undefined"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_engines_node_ranges() {
        assert_eq!(parse_min_node_major(&serde_json::json!({ "node": ">=18.12.0" })), Some(18));
        assert_eq!(parse_min_node_major(&serde_json::json!({ "node": "^20.19.0 || >=22.12.0" })), Some(20));
        assert_eq!(parse_min_node_major(&serde_json::json!({ "node": ">=22" })), Some(22));
    }
}
