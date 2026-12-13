//! Whole-program anti-slop rules mined from production reviews and real-world incidents:
//! - `edge-top-level-node-import` (P1, Architecture)
//! - `node-engine-unsupported-api` (P1, Correctness)

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, RuleId};
use crate::model::{FileKind, ImportKind, Program, Resolution};
use crate::plan::intent::runtime_for_file;

pub static EDGE_TOP_LEVEL_NODE_IMPORT: Rule = Rule {
    id: "edge-top-level-node-import",
    summary: "A top-level static `node:*` builtin import in an edge/worker-targeted package crashes non-Node runtimes at module load",
    help: "load Node builtins lazily via `await import('node:...')` inside Node-only code paths, or move the file under a Node-only subpath",
    profile: None,
    priority: Priority::P1,
    category: Category::Architecture,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(check_edge_node_imports),
    rewitness: None,
};

pub static NODE_ENGINE_UNSUPPORTED_API: Rule = Rule {
    id: "node-engine-unsupported-api",
    summary: "A runtime API newer than the package's declared `engines.node` minimum version crashes on supported Node releases",
    help: "use a spec-exact inline helper or raise `package.json#engines.node`",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(check_node_engine_apis),
    rewitness: None,
};

fn is_node_only_path(path: &str) -> bool {
    path.split('/').any(|seg| matches!(seg, "node" | "cli" | "bin" | "scripts" | "test" | "tests" | "fixtures" | "__tests__"))
        || path.contains(".node.")
        || path.contains(".cli.")
        || path.contains(".fixture.")
        || path.contains(".spec.")
        || path.contains(".test.")
}

/// Collect all edge/worker export target strings (`workerd`, `worker`, `edge-light`, `edge`)
/// from a `package.json#exports` JSON value.
fn collect_edge_export_targets(val: &serde_json::Value, out: &mut Vec<String>) {
    match val {
        serde_json::Value::Object(map) => {
            for (k, v) in map {
                if matches!(k.to_ascii_lowercase().as_str(), "workerd" | "worker" | "edge-light" | "edge") {
                    collect_strings(v, out);
                } else {
                    collect_edge_export_targets(v, out);
                }
            }
        }
        serde_json::Value::Array(arr) => {
            for v in arr {
                collect_edge_export_targets(v, out);
            }
        }
        _ => {}
    }
}

fn collect_strings(val: &serde_json::Value, out: &mut Vec<String>) {
    match val {
        serde_json::Value::String(s) => out.push(s.clone()),
        serde_json::Value::Object(map) => {
            for (k, v) in map {
                if !k.eq_ignore_ascii_case("types") {
                    collect_strings(v, out);
                }
            }
        }
        serde_json::Value::Array(arr) => {
            for v in arr {
                collect_strings(v, out);
            }
        }
        _ => {}
    }
}

/// Resolve an export target like `./dist/server/runtime/index.js` inside `pkg_dir` to a
/// matching source `FileId` (e.g. `<pkg_dir>/src/server/runtime/index.ts`), if present.
fn resolve_edge_entry(program: &Program, pkg_dir: &str, target: &str) -> Option<usize> {
    let rel = target.strip_prefix("./").unwrap_or(target);
    let stem = rel
        .strip_suffix(".mjs")
        .or_else(|| rel.strip_suffix(".cjs"))
        .or_else(|| rel.strip_suffix(".js"))
        .or_else(|| rel.strip_suffix(".ts"))
        .unwrap_or(rel);
    let candidates_rel: Vec<String> = if let Some(rest) = stem.strip_prefix("dist/esm/") {
        vec![format!("src/{rest}"), rest.to_string()]
    } else if let Some(rest) = stem.strip_prefix("dist/cjs/") {
        vec![format!("src/{rest}"), rest.to_string()]
    } else if let Some(rest) = stem.strip_prefix("dist/") {
        vec![format!("src/{rest}"), rest.to_string()]
    } else {
        vec![stem.to_string()]
    };
    let prefix = if pkg_dir.is_empty() { String::new() } else { format!("{pkg_dir}/") };
    for base in candidates_rel {
        for ext in [".ts", ".tsx", ".mts", ".js", ".mjs"] {
            let full = format!("{prefix}{base}{ext}");
            if let Some(id) = program.file(&crate::model::RepoPath::new(&full)) {
                return Some(id);
            }
        }
    }
    None
}

/// True when `file` has at least one direct runtime importer and every direct runtime importer
/// is a Node-only or test/fixture file (e.g. `src/utils/isDocker.ts` only imported by `src/node/...`).
fn only_imported_by_node_code(program: &Program, rev: &[Vec<usize>], file: usize) -> bool {
    if rev[file].is_empty() {
        return false;
    }
    let mut visited = vec![false; program.files.len()];
    let mut stack = rev[file].clone();
    visited[file] = true;
    while let Some(cur) = stack.pop() {
        if visited[cur] {
            continue;
        }
        visited[cur] = true;
        let facts = &program.files[cur];
        if facts.kind != FileKind::Source || is_node_only_path(facts.path.as_str()) {
            // Stop walking once we reach a Node-only/test boundary.
            continue;
        }
        if rev[cur].is_empty() {
            return false;
        }
        stack.extend_from_slice(&rev[cur]);
    }
    true
}

fn check_edge_node_imports(program: &Program, out: &mut Vec<Finding>) {
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); program.files.len()];
    for (from, edges) in program.runtime_edges.iter().enumerate() {
        for edge in edges {
            rev[edge.to].push(from);
        }
    }
    // Precompute exact forward-reachable sets for packages whose `exports` map to real source files.
    let mut pkg_edge_reachable: std::collections::BTreeMap<String, Option<Vec<bool>>> = std::collections::BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        if !runtime_for_file(program, &facts.path).is_edge || is_node_only_path(facts.path.as_str()) {
            continue;
        }
        let reachable_via_exports = if let Some(pkg) = program.workspace.package_of(&facts.path) {
            let entry = pkg_edge_reachable.entry(pkg.dir.clone()).or_insert_with(|| {
                let mut targets = Vec::new();
                collect_edge_export_targets(&pkg.manifest["exports"], &mut targets);
                let seeds: Vec<usize> = targets.iter().filter_map(|t| resolve_edge_entry(program, &pkg.dir, t)).collect();
                if seeds.is_empty() {
                    return None;
                }
                let mut reach = vec![false; program.files.len()];
                let mut stack = seeds;
                while let Some(cur) = stack.pop() {
                    if reach[cur] {
                        continue;
                    }
                    reach[cur] = true;
                    for edge in &program.runtime_edges[cur] {
                        if !reach[edge.to] {
                            stack.push(edge.to);
                        }
                    }
                }
                Some(reach)
            });
            entry.as_ref().map(|r| r[file])
        } else {
            None
        };
        let is_edge_loaded = match reachable_via_exports {
            Some(reached) => reached,
            None => !only_imported_by_node_code(program, &rev, file),
        };
        if !is_edge_loaded {
            continue;
        }
        for (idx, imp) in facts.imports.iter().enumerate() {
            if imp.type_only || !matches!(imp.kind, ImportKind::Static | ImportKind::ReExport | ImportKind::Require) {
                continue;
            }
            let is_node = imp.specifier.starts_with("node:") || program.resolutions[file].get(idx) == Some(&Resolution::Builtin);
            if !is_node {
                continue;
            }
            out.push(Finding {
                rule: RuleId::of(&EDGE_TOP_LEVEL_NODE_IMPORT),
                path: facts.path.clone(),
                span: imp.span,
                anchor: imp.anchor.clone(),
                content: xxhash_rust::xxh3::xxh3_64(imp.specifier.as_bytes()),
                measure: 1,
                message: format!(
                    "top-level Node builtin import `{}` in an edge-targeted package crashes non-Node runtimes at load",
                    imp.specifier
                ),
                witness: Vec::new(),
                evidence: Default::default(),
                trace: Vec::new(),
            });
        }
    }
}

/// Builtin runtime APIs and the minimum Node.js major version that ships them natively.
const NODE_APIS: &[(&str, &str, u32, &str)] = &[
    ("Promise", "withResolvers", 22, "Promise.withResolvers()"),
    ("Object", "groupBy", 21, "Object.groupBy()"),
    ("Map", "groupBy", 21, "Map.groupBy()"),
    ("Object", "hasOwn", 16, "Object.hasOwn()"),
];

const ARRAY_IMMUTABLE_APIS: &[(&str, u32)] = &[("toSorted", 20), ("toReversed", 20), ("toSpliced", 20)];

fn check_node_engine_apis(program: &Program, out: &mut Vec<Finding>) {
    for facts in &program.files {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        let Some(min_node) = runtime_for_file(program, &facts.path).node_major else { continue };
        let text = program.snapshot.text(&facts.path).map_or("", |t| t.as_ref());
        for func in &facts.functions {
            for call in &func.calls {
                if let Some(&(root, method, needed, label)) =
                    NODE_APIS.iter().find(|&&(r, m, _, _)| call.root.as_deref() == Some(r) && call.name == m)
                    && min_node < needed
                {
                    // Skip feature-detected polyfill branches.
                    if text.contains(&format!("'{method}' in {root}")) || text.contains(&format!("typeof {root}.{method}")) {
                        continue;
                    }
                    out.push(Finding {
                        rule: RuleId::of(&NODE_ENGINE_UNSUPPORTED_API),
                        path: facts.path.clone(),
                        span: call.span,
                        anchor: func.anchor.clone(),
                        content: xxhash_rust::xxh3::xxh3_64(label.as_bytes()),
                        measure: 1,
                        message: format!("`{label}` requires Node >= {needed}, but `engines.node` allows Node {min_node}"),
                        witness: Vec::new(),
                        evidence: Default::default(),
                        trace: Vec::new(),
                    });
                } else if let Some(&(method, needed)) = ARRAY_IMMUTABLE_APIS.iter().find(|&&(m, _)| call.name == m)
                    && min_node < needed
                    && call.root.is_some()
                {
                    if text.contains(&format!("'{method}' in")) {
                        continue;
                    }
                    out.push(Finding {
                        rule: RuleId::of(&NODE_ENGINE_UNSUPPORTED_API),
                        path: facts.path.clone(),
                        span: call.span,
                        anchor: func.anchor.clone(),
                        content: xxhash_rust::xxh3::xxh3_64(method.as_bytes()),
                        measure: 1,
                        message: format!("`.{method}()` requires Node >= {needed}, but `engines.node` allows Node {min_node}"),
                        witness: Vec::new(),
                        evidence: Default::default(),
                        trace: Vec::new(),
                    });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    #[test]
    fn flags_edge_node_import_and_unsupported_node_api() {
        let snap = Snapshot::from_texts(&[
            (
                "package.json",
                r#"{ "name": "edge-lib", "engines": { "node": ">=20.0.0" }, "exports": { ".": { "workerd": "./dist/edge.js", "default": "./dist/index.js" } } }"#,
            ),
            (
                "src/shared.ts",
                "import fs from 'node:fs'\nexport function make() { const d = Promise.withResolvers<number>(); return [fs, d] }\n",
            ),
        ]);
        let policy = Policy::load(&snap, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snap, &policy).unwrap();
        let rules: Vec<&str> = analysis.findings.iter().map(|f| f.rule.name()).collect();
        assert!(rules.contains(&"edge-top-level-node-import"), "{rules:?}");
        assert!(rules.contains(&"node-engine-unsupported-api"), "{rules:?}");
    }

    #[test]
    fn skips_node_builtin_helper_only_imported_by_node_code() {
        let snap = Snapshot::from_texts(&[
            (
                "package.json",
                r#"{ "name": "edge-lib", "exports": { ".": { "workerd": "./dist/edge.js", "default": "./dist/index.js" } } }"#,
            ),
            ("src/utils/docker.ts", "import fs from 'node:fs'\nexport function isDocker() { return fs.existsSync('/.dockerenv') }\n"),
            ("src/node/cli.ts", "import { isDocker } from '../utils/docker'\nexport function run() { return isDocker() }\n"),
        ]);
        let policy = Policy::load(&snap, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snap, &policy).unwrap();
        let rules: Vec<&str> = analysis.findings.iter().map(|f| f.rule.name()).collect();
        assert!(!rules.contains(&"edge-top-level-node-import"), "{rules:?}");
    }
}
