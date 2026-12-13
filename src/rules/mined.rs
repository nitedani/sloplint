//! Whole-program anti-slop rules mined from production reviews and real-world incidents:
//! - `edge-top-level-node-import` (P1, Architecture)
//! - `node-engine-unsupported-api` (P1, Correctness)

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, RuleId};
use crate::model::{FileKind, ImportKind, Program, Resolution};
use crate::plan::intent::IntentMap;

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
    path.split('/').any(|seg| matches!(seg, "node" | "cli" | "bin" | "scripts")) || path.contains(".node.") || path.contains(".cli.")
}

fn check_edge_node_imports(program: &Program, out: &mut Vec<Finding>) {
    let intent = IntentMap::build(program);
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        if !intent.module(file).runtime.is_edge || is_node_only_path(facts.path.as_str()) {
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
    let intent = IntentMap::build(program);
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        let Some(min_node) = intent.module(file).runtime.node_major else { continue };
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
}
