pub mod go;
pub mod python;
pub mod rust_lang;
pub mod ts_js;

use crate::config::Config;
use crate::ir::{
    CommentItem, FileFacts, Lang, NormToken, Suppression, Workspace, is_entry_path, is_test_path,
};
use ignore::WalkBuilder;
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use tree_sitter::{Node, Parser, Tree};

pub fn parse_workspace(
    root: &Path,
    cfg: &Config,
    lang_filter: Option<&HashSet<String>>,
) -> Result<Workspace, String> {
    let abs_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let mut paths: Vec<(String, PathBuf, Lang)> = Vec::new();

    let walker = WalkBuilder::new(&abs_root)
        .hidden(false)
        .git_ignore(true)
        .git_global(true)
        .git_exclude(true)
        .build();

    for entry in walker.flatten() {
        if !entry.file_type().is_some_and(|t| t.is_file()) {
            continue;
        }
        let abs = entry.into_path();
        let Ok(rel) = abs.strip_prefix(&abs_root) else {
            continue;
        };
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        if cfg.is_excluded(&rel_str) {
            continue;
        }
        let Some(ext) = abs.extension().and_then(|e| e.to_str()) else {
            continue;
        };
        let Some(lang) = Lang::from_extension(ext) else {
            continue;
        };
        if let Some(filter) = lang_filter
            && !filter.contains(lang.family())
        {
            continue;
        }
        paths.push((rel_str, abs, lang));
    }

    let entry_files = discover_manifest_entries(&abs_root);

    let parsed: Vec<FileFacts> = paths
        .into_par_iter()
        .filter_map(|(rel, abs, lang)| {
            let src = fs::read_to_string(&abs).ok()?;
            // Skip very large generated/bundled files (> 1 MB).
            if src.len() > 1_000_000 {
                return None;
            }
            parse_file(&rel, lang, &src, entry_files.contains(&rel))
        })
        .collect();

    let mut ws = Workspace::default();
    for f in parsed {
        ws.files.insert(f.rel_path.clone(), f);
    }

    resolve_workspace_edges(&mut ws);
    Ok(ws)
}

fn discover_manifest_entries(root: &Path) -> HashSet<String> {
    let mut entries = HashSet::new();
    let walker = WalkBuilder::new(root)
        .hidden(false)
        .git_ignore(true)
        .max_depth(Some(4))
        .build();

    for entry in walker.flatten() {
        if !entry.file_type().is_some_and(|t| t.is_file()) {
            continue;
        }
        let p = entry.path();
        if p.file_name().and_then(|n| n.to_str()) != Some("package.json") {
            continue;
        }
        let Ok(raw) = fs::read_to_string(p) else {
            continue;
        };
        let Ok(val) = serde_json::from_str::<serde_json::Value>(&raw) else {
            continue;
        };
        let dir = p.parent().unwrap_or(root);
        let mut raw_specs = Vec::new();
        for key in ["main", "module", "types"] {
            if let Some(s) = val.get(key).and_then(|v| v.as_str()) {
                raw_specs.push(s.to_string());
            }
        }
        if let Some(bin) = val.get("bin") {
            match bin {
                serde_json::Value::String(s) => raw_specs.push(s.clone()),
                serde_json::Value::Object(m) => {
                    for v in m.values() {
                        if let Some(s) = v.as_str() {
                            raw_specs.push(s.to_string());
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(exports) = val.get("exports") {
            collect_json_strings(exports, &mut raw_specs);
        }
        for spec in raw_specs {
            let cleaned = spec.trim_start_matches("./");
            // Map dist/foo.js -> src/foo.ts heuristic too.
            let candidates = [
                cleaned.to_string(),
                cleaned.replace("dist/", "src/").replace(".js", ".ts"),
                cleaned.replace("dist/", "src/").replace(".mjs", ".ts"),
            ];
            for cand in candidates {
                let full = dir.join(&cand);
                if let Ok(rel) = full.strip_prefix(root) {
                    entries.insert(rel.to_string_lossy().replace('\\', "/"));
                }
            }
        }
    }
    entries
}

fn collect_json_strings(v: &serde_json::Value, out: &mut Vec<String>) {
    match v {
        serde_json::Value::String(s) => out.push(s.clone()),
        serde_json::Value::Array(a) => {
            for item in a {
                collect_json_strings(item, out);
            }
        }
        serde_json::Value::Object(m) => {
            for item in m.values() {
                collect_json_strings(item, out);
            }
        }
        _ => {}
    }
}

pub fn parse_file(
    rel_path: &str,
    lang: Lang,
    source: &str,
    manifest_entry: bool,
) -> Option<FileFacts> {
    let mut parser = Parser::new();
    let ts_lang: tree_sitter::Language = match lang {
        Lang::TypeScript => tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into(),
        Lang::Tsx => tree_sitter_typescript::LANGUAGE_TSX.into(),
        Lang::JavaScript => tree_sitter_javascript::LANGUAGE.into(),
        Lang::Python => tree_sitter_python::LANGUAGE.into(),
        Lang::Rust => tree_sitter_rust::LANGUAGE.into(),
        Lang::Go => tree_sitter_go::LANGUAGE.into(),
    };
    parser.set_language(&ts_lang).ok()?;
    let tree = parser.parse(source, None)?;

    let source_lines: Vec<String> = source.lines().map(str::to_string).collect();
    let is_test = is_test_path(rel_path);
    let is_entry = manifest_entry || is_entry_path(rel_path);

    let (comments, suppressions) = extract_comments(&tree, source);
    let (tokens, referenced_names) = extract_tokens_and_refs(&tree, source);
    let uses_fake_timers = source.contains("useFakeTimers")
        || source.contains("FakeTimers")
        || source.contains("freeze_time")
        || source.contains("tokio::time::pause");

    let mut facts = FileFacts {
        rel_path: rel_path.to_string(),
        lang,
        is_test,
        is_entry,
        source_lines,
        imports: Vec::new(),
        exports: Vec::new(),
        functions: Vec::new(),
        field_accesses: Vec::new(),
        catches: Vec::new(),
        escape_hatches: Vec::new(),
        time_calls: Vec::new(),
        comments,
        tokens,
        suppressions,
        referenced_names,
        uses_fake_timers,
    };

    match lang {
        Lang::TypeScript | Lang::Tsx | Lang::JavaScript => ts_js::lower(&tree, source, &mut facts),
        Lang::Python => python::lower(&tree, source, &mut facts),
        Lang::Rust => rust_lang::lower(&tree, source, &mut facts),
        Lang::Go => go::lower(&tree, source, &mut facts),
    }

    Some(facts)
}

fn resolve_workspace_edges(ws: &mut Workspace) {
    let known: HashSet<String> = ws.files.keys().cloned().collect();
    let mut mod_to_file: HashMap<String, String> = HashMap::new();
    for rel in &known {
        let no_ext = strip_known_ext(rel);
        mod_to_file.insert(no_ext.to_string(), rel.clone());
        if let Some(stem) = no_ext.strip_suffix("/index") {
            mod_to_file.insert(stem.to_string(), rel.clone());
        }
        if let Some(stem) = no_ext.strip_suffix("/mod") {
            mod_to_file.insert(stem.to_string(), rel.clone());
        }
        if let Some(stem) = no_ext.strip_suffix("/__init__") {
            mod_to_file.insert(stem.to_string(), rel.clone());
        }
    }

    let keys: Vec<String> = ws.files.keys().cloned().collect();
    for rel in keys {
        let lang = ws.files[&rel].lang;
        let dir = Path::new(&rel).parent().unwrap_or_else(|| Path::new(""));
        let imports_len = ws.files[&rel].imports.len();
        for idx in 0..imports_len {
            let spec = ws.files[&rel].imports[idx].spec.clone();
            let resolved = resolve_spec(lang, dir, &spec, &known, &mod_to_file);
            if let Some(target) = &resolved
                && target != &rel
            {
                let edge = &ws.files[&rel].imports[idx];
                if !edge.is_type_only {
                    ws.runtime_edges
                        .entry(rel.clone())
                        .or_default()
                        .push((target.clone(), edge.line));
                }
                ws.all_edges
                    .entry(rel.clone())
                    .or_default()
                    .push(target.clone());
            }
            ws.files.get_mut(&rel).unwrap().imports[idx].resolved = resolved;
        }
    }
}

fn strip_known_ext(p: &str) -> &str {
    for ext in [
        ".tsx", ".ts", ".mts", ".cts", ".jsx", ".js", ".mjs", ".cjs", ".py", ".rs", ".go",
    ] {
        if let Some(s) = p.strip_suffix(ext) {
            return s;
        }
    }
    p
}

fn resolve_spec(
    lang: Lang,
    from_dir: &Path,
    spec: &str,
    known: &HashSet<String>,
    mod_to_file: &HashMap<String, String>,
) -> Option<String> {
    match lang {
        Lang::TypeScript | Lang::Tsx | Lang::JavaScript => {
            if !spec.starts_with('.') {
                return None;
            }
            let joined = normalize_rel_path(&from_dir.join(spec));
            if known.contains(&joined) {
                return Some(joined);
            }
            let stripped = strip_known_ext(&joined);
            if let Some(hit) = mod_to_file.get(stripped) {
                return Some(hit.clone());
            }
            None
        }
        Lang::Python => {
            if spec.starts_with('.') {
                let dots = spec.bytes().take_while(|&b| b == b'.').count();
                let mut base = from_dir.to_path_buf();
                for _ in 1..dots {
                    base.pop();
                }
                let tail = spec[dots..].replace('.', "/");
                let cand = if tail.is_empty() {
                    normalize_rel_path(&base)
                } else {
                    normalize_rel_path(&base.join(tail))
                };
                mod_to_file.get(&cand).cloned()
            } else {
                let path = spec.replace('.', "/");
                mod_to_file.get(&path).cloned()
            }
        }
        Lang::Rust => {
            let trimmed = spec
                .strip_prefix("crate::")
                .map(|s| format!("src/{}", s.replace("::", "/")))
                .or_else(|| {
                    spec.strip_prefix("super::").map(|s| {
                        let mut base = from_dir.to_path_buf();
                        base.pop();
                        normalize_rel_path(&base.join(s.replace("::", "/")))
                    })
                })
                .or_else(|| {
                    spec.strip_prefix("self::")
                        .map(|s| normalize_rel_path(&from_dir.join(s.replace("::", "/"))))
                })?;
            // Walk prefixes (e.g. `src/ir/Lang` -> `src/ir`) to find owning module file.
            let mut cur = trimmed.as_str();
            loop {
                if let Some(hit) = mod_to_file.get(cur) {
                    return Some(hit.clone());
                }
                match cur.rsplit_once('/') {
                    Some((parent, _)) => cur = parent,
                    None => return None,
                }
            }
        }
        Lang::Go => {
            // Local package suffix match for workspace-internal Go imports.
            let suffix = spec.rsplit('/').next()?;
            mod_to_file
                .iter()
                .find(|(k, _)| k.ends_with(&format!("/{suffix}")) || k.as_str() == suffix)
                .map(|(_, v)| v.clone())
        }
    }
}

fn normalize_rel_path(path: &Path) -> String {
    let mut parts: Vec<String> = Vec::new();
    for comp in path.components() {
        match comp {
            std::path::Component::Normal(os) => parts.push(os.to_string_lossy().into_owned()),
            std::path::Component::ParentDir => {
                parts.pop();
            }
            _ => {}
        }
    }
    parts.join("/")
}

pub fn node_text<'a>(node: Node<'a>, source: &'a str) -> &'a str {
    source.get(node.byte_range()).unwrap_or("")
}

pub fn field_text(node: Node<'_>, field: &str, source: &str) -> String {
    node.child_by_field_name(field)
        .map(|n| node_text(n, source).to_string())
        .unwrap_or_default()
}

fn extract_comments(tree: &Tree, source: &str) -> (Vec<CommentItem>, Vec<Suppression>) {
    let mut comments = Vec::new();
    let mut suppressions = Vec::new();
    let mut stack = vec![tree.root_node()];
    while let Some(node) = stack.pop() {
        let k = node.kind();
        if k.contains("comment") {
            let line = node.start_position().row + 1;
            let col = node.start_position().column + 1;
            let raw = node_text(node, source);
            if let Some(sup) = parse_suppression(raw, line) {
                suppressions.push(sup);
            }
            comments.push(CommentItem {
                line,
                col,
                text: raw.to_string(),
            });
            continue;
        }
        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            stack.push(child);
        }
    }
    comments.sort_by_key(|c| (c.line, c.col));
    (comments, suppressions)
}

fn parse_suppression(raw: &str, line: usize) -> Option<Suppression> {
    let body = raw
        .trim()
        .trim_start_matches("//")
        .trim_start_matches('#')
        .trim_start_matches("/*")
        .trim_end_matches("*/")
        .trim();
    let rest = body.strip_prefix("sloplint-ignore")?;
    let rest = rest.trim();
    if rest.is_empty() {
        return Some(Suppression {
            line,
            rule: "*".into(),
            has_reason: false,
        });
    }
    if let Some((rule, reason)) = rest.split_once(':') {
        let rule = rule.trim();
        let reason = reason.trim();
        return Some(Suppression {
            line,
            rule: if rule.is_empty() { "*".into() } else { rule.into() },
            has_reason: reason.len() >= 6,
        });
    }
    Some(Suppression {
        line,
        rule: rest.split_whitespace().next().unwrap_or("*").into(),
        has_reason: false,
    })
}

fn extract_tokens_and_refs(tree: &Tree, source: &str) -> (Vec<NormToken>, HashSet<String>) {
    let mut tokens = Vec::new();
    let mut refs = HashSet::new();
    collect_tokens(tree.root_node(), source, &mut tokens, &mut refs);
    (tokens, refs)
}

fn collect_tokens(
    node: Node<'_>,
    source: &str,
    tokens: &mut Vec<NormToken>,
    refs: &mut HashSet<String>,
) {
    let k = node.kind();
    // Skip comments and import/use declarations from clone tokens.
    if k.contains("comment") {
        return;
    }
    let skip_clone_subtree = matches!(
        k,
        "import_statement"
            | "import_from_statement"
            | "use_declaration"
            | "import_declaration"
            | "type_alias_declaration"
            | "interface_declaration"
    );

    if node.child_count() == 0 {
        let txt = node_text(node, source).trim();
        if txt.is_empty() {
            return;
        }
        if matches!(
            k,
            "identifier"
                | "property_identifier"
                | "type_identifier"
                | "field_identifier"
                | "shorthand_property_identifier"
                | "shorthand_property_identifier_pattern"
        ) {
            refs.insert(txt.to_string());
            if !skip_clone_subtree {
                tokens.push(NormToken {
                    sym: "$ID".into(),
                    line: node.start_position().row + 1,
                });
            }
            return;
        }
        if !skip_clone_subtree {
            let sym = if k.contains("string") || k.contains("number") || k.contains("literal") {
                "$LIT".into()
            } else {
                txt.to_string()
            };
            tokens.push(NormToken {
                sym,
                line: node.start_position().row + 1,
            });
        }
        return;
    }

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if skip_clone_subtree {
            // Still collect referenced identifiers inside imports/types for unused-export tracking.
            collect_refs_only(child, source, refs);
        } else {
            collect_tokens(child, source, tokens, refs);
        }
    }
}

fn collect_refs_only(node: Node<'_>, source: &str, refs: &mut HashSet<String>) {
    let k = node.kind();
    if node.child_count() == 0 {
        if matches!(
            k,
            "identifier"
                | "property_identifier"
                | "type_identifier"
                | "field_identifier"
                | "shorthand_property_identifier"
        ) {
            let txt = node_text(node, source).trim();
            if !txt.is_empty() {
                refs.insert(txt.to_string());
            }
        }
        return;
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        collect_refs_only(child, source, refs);
    }
}

/// Computes SonarSource cognitive complexity and max control-flow nesting depth for a function body.
pub fn measure_complexity(body: Node<'_>, source: &str) -> (usize, usize) {
    let mut score = 0usize;
    let mut max_depth = 0usize;
    walk_complexity(body, source, 0, &mut score, &mut max_depth);
    (score, max_depth)
}

fn walk_complexity(
    node: Node<'_>,
    source: &str,
    depth: usize,
    score: &mut usize,
    max_depth: &mut usize,
) {
    let k = node.kind();
    // Don't double-count nested function definitions' bodies inside outer function's complexity?
    // Actually nested callbacks increase nesting by 1 in SonarSource cognitive complexity.
    let nests = matches!(
        k,
        "if_statement"
            | "if_expression"
            | "for_statement"
            | "for_in_statement"
            | "for_expression"
            | "while_statement"
            | "while_expression"
            | "do_statement"
            | "loop_expression"
            | "switch_statement"
            | "match_expression"
            | "expression_switch_statement"
            | "type_switch_statement"
            | "select_statement"
            | "catch_clause"
            | "except_clause"
            | "ternary_expression"
            | "conditional_expression"
    );

    let mut next_depth = depth;
    if nests {
        // `else if` doesn't add nesting penalty on top of its parent `if`.
        let is_else_if = (k == "if_statement" || k == "if_expression")
            && node
                .parent()
                .is_some_and(|p| p.kind() == "else_clause" || p.kind() == "elif_clause");
        if is_else_if {
            *score += 1;
        } else {
            *score += 1 + depth;
            next_depth = depth + 1;
            if next_depth > *max_depth {
                *max_depth = next_depth;
            }
        }
    } else if matches!(k, "else_clause" | "elif_clause") {
        // Plain `else` adds +1 without nesting bump (if it holds `else if`, the child counts it).
        let has_nested_if = (0..node.child_count())
            .filter_map(|i| node.child(i))
            .any(|c| c.kind() == "if_statement" || c.kind() == "if_expression");
        if !has_nested_if {
            *score += 1;
        }
    } else if matches!(k, "binary_expression" | "boolean_operator") {
        let txt = node_text(node, source);
        if txt.contains("&&") || txt.contains("||") || k == "boolean_operator" {
            // Count operator sequence transitions (+1 per distinct chain).
            let parent_same = node.parent().is_some_and(|p| p.kind() == k);
            if !parent_same {
                *score += 1;
            }
        }
    }

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_complexity(child, source, next_depth, score, max_depth);
    }
}

/// Counts assertions and detects tautologies inside a test function body using AST nodes (ignoring string fixtures).
pub fn analyze_test_body(body: Node<'_>, source: &str) -> (usize, bool) {
    let mut count = 0usize;
    let mut tautology = false;
    let mut stack = vec![body];
    while let Some(node) = stack.pop() {
        let k = node.kind();
        if k.contains("string") || k.contains("comment") {
            continue;
        }
        if matches!(
            k,
            "call_expression" | "call" | "assert_statement" | "macro_invocation"
        ) {
            let txt = node_text(node, source);
            if matches!(
                txt.split('(').next().unwrap_or("").trim(),
                "expect" | "assert" | "assert!" | "assert_eq!" | "assert_ne!" | "check"
            ) || txt.starts_with("assert ")
                || txt.starts_with("assert.")
                || txt.starts_with("assert_")
                || txt.starts_with("t.Error")
                || txt.starts_with("t.Fatal")
                || txt.starts_with("t.Fail")
                || txt.starts_with("require.")
            {
                count += 1;
            }
            let compact: String = txt.chars().filter(|c| !c.is_whitespace()).collect();
            if matches!(
                compact.as_str(),
                "expect(true).toBe(true)"
                    | "expect(true).toEqual(true)"
                    | "expect(false).toBe(false)"
                    | "expect(1).toBe(1)"
                    | "assertTrue"
                    | "assert!(true)"
                    | "assert_eq!(true,true)"
                    | "assert_eq!(1,1)"
            ) {
                tautology = true;
            }
        }
        let mut c = node.walk();
        for ch in node.children(&mut c) {
            stack.push(ch);
        }
    }
    (count, tautology)
}

pub fn push_star_import(facts: &mut FileFacts, spec: String, line: usize) {
    if !spec.is_empty() {
        facts.imports.push(crate::ir::ImportEdge {
            spec,
            resolved: None,
            names: vec!["*".into()],
            is_type_only: false,
            line,
        });
    }
}

pub fn record_catch_body(
    body: Node<'_>,
    source: &str,
    line: usize,
    empty_kind: Option<&str>,
    fail_open_literals: &[&str],
    log_or_throw_markers: &[&str],
    facts: &mut FileFacts,
) {
    let mut c = body.walk();
    let stmts: Vec<Node<'_>> = body
        .named_children(&mut c)
        .filter(|n| !n.kind().contains("comment"))
        .collect();
    let mut cc = body.walk();
    let has_comment = body.children(&mut cc).any(|n| n.kind().contains("comment"));
    if has_comment {
        return;
    }
    let is_empty = stmts.is_empty()
        || (stmts.len() == 1 && empty_kind.is_some_and(|k| stmts[0].kind() == k));
    if is_empty {
        facts.catches.push(crate::ir::CatchSite {
            line,
            is_empty: true,
            is_fail_open: false,
        });
        return;
    }
    let body_txt = node_text(body, source);
    if log_or_throw_markers.iter().any(|m| body_txt.contains(m)) {
        return;
    }
    if stmts.len() == 1 && stmts[0].kind() == "return_statement" {
        let ret = stmts[0].named_child(0).map(|n| node_text(n, source).trim());
        if ret.is_none() || ret.is_some_and(|r| fail_open_literals.contains(&r)) {
            facts.catches.push(crate::ir::CatchSite {
                line,
                is_empty: false,
                is_fail_open: true,
            });
        }
    }
}

pub fn record_private_field(
    receiver: &str,
    field: &str,
    self_names: &[&str],
    line: usize,
    facts: &mut FileFacts,
) {
    if receiver.is_empty()
        || self_names.contains(&receiver)
        || field.len() <= 1
        || !field.starts_with('_')
        || field.starts_with("__")
    {
        return;
    }
    facts.field_accesses.push(crate::ir::FieldAccess {
        field: field.to_string(),
        line,
        is_private_like: true,
    });
}

#[allow(clippy::too_many_arguments)]
pub fn build_fn_decl(
    node: Node<'_>,
    body: Node<'_>,
    source: &str,
    name: String,
    owner_type: Option<&str>,
    params: Vec<String>,
    is_exported: bool,
    is_test: bool,
    delegates_to: Option<String>,
    receiver_kw: &str,
) -> crate::ir::FnDecl {
    let line = node.start_position().row + 1;
    let end_line = node.end_position().row + 1;
    let (cognitive, max_nesting) = measure_complexity(body, source);
    let mutates_state = check_mutates_state(body, source, receiver_kw);
    let (assertion_count, has_tautology) = if is_test {
        analyze_test_body(body, source)
    } else {
        (0, false)
    };
    crate::ir::FnDecl {
        name,
        owner_type: owner_type.map(str::to_string),
        line,
        end_line,
        params,
        body_lines: end_line.saturating_sub(line) + 1,
        cognitive,
        max_nesting,
        is_exported,
        is_test,
        delegates_to,
        mutates_state,
        assertion_count,
        has_tautology,
    }
}

pub fn check_mutates_state(body: Node<'_>, source: &str, receiver_kw: &str) -> bool {
    let txt = node_text(body, source);
    // Direct field write on this/self (`this.x = ...` excluding `===`/`==`/`!=`).
    let prefix = format!("{receiver_kw}.");
    for (idx, _) in txt.match_indices(&prefix) {
        let after = &txt[idx + prefix.len()..];
        // Read identifier chain then check for single `=` or `+=`/`-=` or mutating call.
        let rest = after.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_' || c == '.');
        let rest_trim = rest.trim_start();
        if (rest_trim.starts_with('=') && !rest_trim.starts_with("=="))
            || rest_trim.starts_with("+=")
            || rest_trim.starts_with("-=")
            || rest_trim.starts_with("++")
            || rest_trim.starts_with("--")
        {
            return true;
        }
        for m in [
            ".push(", ".pop(", ".set(", ".delete(", ".clear(", ".splice(", ".shift(", ".unshift(",
            ".append(", ".insert(", ".remove(", ".update(",
        ] {
            if after.starts_with(m) || after.split('\n').next().is_some_and(|l| l.contains(m)) {
                return true;
            }
        }
    }
    false
}
