use crate::ir::{EscapeHatch, ExportDecl, FileFacts, FnDecl, ImportEdge, TimeCall};
use crate::lang::{
    analyze_test_body, build_fn_decl, measure_complexity, node_text, record_catch_body,
    record_private_field,
};
use tree_sitter::{Node, Tree};

pub fn lower(tree: &Tree, source: &str, facts: &mut FileFacts) {
    let root = tree.root_node();
    walk_node(root, source, facts, None, false);
    // Scan comments for @ts-ignore / bare @ts-expect-error escape hatches.
    for c in &facts.comments {
        let trimmed = c.text.trim();
        if trimmed.contains("@ts-ignore") || trimmed.contains("@ts-nocheck") {
            facts.escape_hatches.push(EscapeHatch {
                line: c.line,
                col: c.col,
                kind: if trimmed.contains("@ts-nocheck") {
                    "@ts-nocheck"
                } else {
                    "@ts-ignore"
                },
            });
        } else if let Some(idx) = trimmed.find("@ts-expect-error") {
            let after = trimmed[idx + "@ts-expect-error".len()..]
                .trim_end_matches("*/")
                .trim_start_matches(|ch: char| ch == ':' || ch == '-' || ch.is_whitespace())
                .trim();
            if after.len() < 4 {
                facts.escape_hatches.push(EscapeHatch {
                    line: c.line,
                    col: c.col,
                    kind: "@ts-expect-error (no reason)",
                });
            }
        }
    }
}

fn walk_node(
    node: Node<'_>,
    source: &str,
    facts: &mut FileFacts,
    owner_type: Option<&str>,
    in_exported: bool,
) {
    match node.kind() {
        "import_statement" => {
            lower_import(node, source, facts);
            return;
        }
        "export_statement" => {
            lower_export(node, source, facts);
            return;
        }
        "function_declaration" | "generator_function_declaration" => {
            if let Some(f) = lower_fn(node, source, owner_type, in_exported, facts.is_test) {
                facts.functions.push(f);
            }
        }
        "method_definition" => {
            if let Some(f) = lower_fn(node, source, owner_type, false, facts.is_test) {
                facts.functions.push(f);
            }
        }
        "lexical_declaration" | "variable_declaration" => {
            lower_var_decl(node, source, facts, owner_type, in_exported);
        }
        "class_declaration" | "abstract_class_declaration" | "interface_declaration" => {
            let name = node
                .child_by_field_name("name")
                .map(|n| node_text(n, source).to_string())
                .unwrap_or_default();
            if !name.is_empty() {
                let mut cursor = node.walk();
                for child in node.children(&mut cursor) {
                    walk_node(child, source, facts, Some(&name), false);
                }
                return;
            }
        }
        "catch_clause" => {
            lower_catch(node, source, facts);
        }
        "call_expression" => {
            lower_call(node, source, facts);
        }
        "member_expression" => {
            lower_member(node, source, facts);
        }
        "as_expression" => {
            if !facts.is_test {
                check_as_escape(node, source, facts);
            }
        }
        "predefined_type"
            if !facts.is_test
                && node_text(node, source) == "any"
                && !is_inside_as_any(node)
                && !is_catch_param_any(node) =>
        {
            facts.escape_hatches.push(EscapeHatch {
                line: node.start_position().row + 1,
                col: node.start_position().column + 1,
                kind: "explicit `any`",
            });
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_node(child, source, facts, owner_type, false);
    }
}

fn lower_import(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    let raw = node_text(node, source);
    let is_type_only = raw.trim_start().starts_with("import type ");
    let spec = node
        .child_by_field_name("source")
        .map(|n| unquote(node_text(n, source)))
        .unwrap_or_default();
    if spec.is_empty() {
        return;
    }
    let mut names = Vec::new();
    collect_import_names(node, source, &mut names);
    facts.imports.push(ImportEdge {
        spec,
        resolved: None,
        names,
        is_type_only,
        line: node.start_position().row + 1,
    });
}

fn collect_import_names(node: Node<'_>, source: &str, out: &mut Vec<String>) {
    match node.kind() {
        "import_specifier" => {
            if let Some(n) = node.child_by_field_name("name") {
                out.push(node_text(n, source).to_string());
            }
            return;
        }
        "namespace_import" => {
            out.push("*".into());
            return;
        }
        "import_clause" => {
            let mut c = node.walk();
            for ch in node.children(&mut c) {
                if ch.kind() == "identifier" {
                    out.push("default".into());
                } else {
                    collect_import_names(ch, source, out);
                }
            }
            return;
        }
        _ => {}
    }
    let mut c = node.walk();
    for ch in node.children(&mut c) {
        collect_import_names(ch, source, out);
    }
}

fn lower_reexport(node: Node<'_>, src_node: Node<'_>, source: &str, facts: &mut FileFacts) {
    let line = node.start_position().row + 1;
    let is_type_only = node_text(node, source).trim_start().starts_with("export type ");
    let spec = unquote(node_text(src_node, source));
    let mut names = Vec::new();
    let mut c = node.walk();
    for ch in node.children(&mut c) {
        if ch.kind() == "*" {
            names.push("*".into());
        } else if ch.kind() == "export_clause" {
            let mut ec = ch.walk();
            for item in ch.children(&mut ec) {
                if item.kind() == "export_specifier"
                    && let Some(n) = item.child_by_field_name("name")
                {
                    let n_txt = node_text(n, source).to_string();
                    names.push(n_txt.clone());
                    let alias = item
                        .child_by_field_name("alias")
                        .map(|a| node_text(a, source).to_string())
                        .unwrap_or(n_txt);
                    facts.exports.push(ExportDecl {
                        name: alias,
                        kind: "reexport",
                        line,
                        is_reexport: true,
                    });
                }
            }
        }
    }
    facts.imports.push(ImportEdge {
        spec,
        resolved: None,
        names,
        is_type_only,
        line,
    });
}

fn record_named_export(ch: Node<'_>, kind: &'static str, source: &str, facts: &mut FileFacts) {
    if let Some(n) = ch.child_by_field_name("name") {
        facts.exports.push(ExportDecl {
            name: node_text(n, source).to_string(),
            kind,
            line: ch.start_position().row + 1,
            is_reexport: false,
        });
    }
    walk_node(ch, source, facts, None, true);
}

fn lower_export(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    if let Some(src_node) = node.child_by_field_name("source") {
        lower_reexport(node, src_node, source, facts);
        return;
    }
    let line = node.start_position().row + 1;
    if node_text(node, source).trim_start().starts_with("export default ") {
        facts.exports.push(ExportDecl {
            name: "default".into(),
            kind: "default",
            line,
            is_reexport: false,
        });
    }
    let mut c = node.walk();
    for ch in node.children(&mut c) {
        match ch.kind() {
            "export_clause" => lower_export_clause(ch, source, facts),
            "function_declaration" | "generator_function_declaration" => {
                record_named_export(ch, "function", source, facts);
            }
            "class_declaration" | "abstract_class_declaration" => {
                record_named_export(ch, "class", source, facts);
            }
            "interface_declaration" | "type_alias_declaration" | "enum_declaration" => {
                record_named_export(ch, "type", source, facts);
            }
            "lexical_declaration" | "variable_declaration" => {
                let mut vc = ch.walk();
                for decl in ch.children(&mut vc) {
                    if decl.kind() == "variable_declarator"
                        && let Some(n) = decl.child_by_field_name("name")
                        && n.kind() == "identifier"
                    {
                        facts.exports.push(ExportDecl {
                            name: node_text(n, source).to_string(),
                            kind: "const",
                            line: decl.start_position().row + 1,
                            is_reexport: false,
                        });
                    }
                }
                walk_node(ch, source, facts, None, true);
            }
            _ => walk_node(ch, source, facts, None, false),
        }
    }
}

fn lower_export_clause(ch: Node<'_>, source: &str, facts: &mut FileFacts) {
    let mut ec = ch.walk();
    for item in ch.children(&mut ec) {
        if item.kind() == "export_specifier"
            && let Some(n) = item
                .child_by_field_name("alias")
                .or_else(|| item.child_by_field_name("name"))
        {
            facts.exports.push(ExportDecl {
                name: node_text(n, source).to_string(),
                kind: "specifier",
                line: item.start_position().row + 1,
                is_reexport: false,
            });
        }
    }
}

fn lower_var_decl(
    node: Node<'_>,
    source: &str,
    facts: &mut FileFacts,
    owner_type: Option<&str>,
    in_exported: bool,
) {
    let mut c = node.walk();
    for decl in node.children(&mut c) {
        if decl.kind() != "variable_declarator" {
            continue;
        }
        let Some(name_node) = decl.child_by_field_name("name") else {
            continue;
        };
        let Some(val_node) = decl.child_by_field_name("value") else {
            continue;
        };
        if matches!(val_node.kind(), "arrow_function" | "function_expression") {
            let name = node_text(name_node, source).to_string();
            if let Some(mut f) = lower_fn(val_node, source, owner_type, in_exported, facts.is_test) {
                f.name = name;
                f.line = decl.start_position().row + 1;
                facts.functions.push(f);
            }
        }
    }
}

fn lower_fn(
    node: Node<'_>,
    source: &str,
    owner_type: Option<&str>,
    is_exported: bool,
    _file_is_test: bool,
) -> Option<FnDecl> {
    let body = node.child_by_field_name("body")?;
    let name = node
        .child_by_field_name("name")
        .map(|n| node_text(n, source).to_string())
        .unwrap_or_default();
    let params = extract_params(node, source);
    let delegates_to = detect_identity_wrapper(body, &params, source);
    Some(build_fn_decl(
        node,
        body,
        source,
        name,
        owner_type,
        params,
        is_exported,
        false,
        delegates_to,
        "this",
    ))
}

fn extract_params(node: Node<'_>, source: &str) -> Vec<String> {
    let mut params = Vec::new();
    if let Some(plist) = node.child_by_field_name("parameters") {
        let mut c = plist.walk();
        for ch in plist.children(&mut c) {
            if matches!(
                ch.kind(),
                "required_parameter" | "optional_parameter" | "rest_pattern" | "identifier"
            ) {
                let p = ch
                    .child_by_field_name("pattern")
                    .map(|n| node_text(n, source))
                    .unwrap_or_else(|| node_text(ch, source));
                let clean = p.trim().trim_start_matches("...").to_string();
                if !clean.is_empty() && clean != "this" {
                    params.push(clean);
                }
            }
        }
    } else if let Some(single) = node.child_by_field_name("parameter") {
        let clean = node_text(single, source).trim().to_string();
        if !clean.is_empty() {
            params.push(clean);
        }
    }
    params
}

/// Detects `const wrap = (a, b) => target(a, b)` or `function wrap(a, b) { return target(a, b) }`.
fn detect_identity_wrapper(body: Node<'_>, params: &[String], source: &str) -> Option<String> {
    let expr = if body.kind() == "statement_block" {
        let stmts: Vec<Node<'_>> = {
            let mut c = body.walk();
            body.named_children(&mut c)
                .filter(|n| !n.kind().contains("comment"))
                .collect()
        };
        if stmts.len() != 1 {
            return None;
        }
        let s = stmts[0];
        if matches!(s.kind(), "return_statement" | "expression_statement") {
            s.named_child(0)?
        } else {
            return None;
        }
    } else {
        body
    };

    // Unwrap `await fn(...)` if trivial.
    let call = if expr.kind() == "await_expression" {
        expr.named_child(0)?
    } else {
        expr
    };
    if call.kind() != "call_expression" {
        return None;
    }
    let callee_node = call.child_by_field_name("function")?;
    let callee = node_text(callee_node, source).trim();
    // Skip `super(...)`, `this.foo(...)` polymorphism overrides, or dynamic expressions.
    if callee.is_empty() || callee == "super" || callee.starts_with("this.") || callee.contains('\n')
    {
        return None;
    }
    let args_node = call.child_by_field_name("arguments")?;
    let args: Vec<String> = {
        let mut c = args_node.walk();
        args_node
            .named_children(&mut c)
            .map(|a| {
                node_text(a, source)
                    .trim()
                    .trim_start_matches("...")
                    .to_string()
            })
            .collect()
    };
    if args.len() == params.len()
        && !params.is_empty()
        && args.iter().zip(params.iter()).all(|(a, p)| a == p)
    {
        return Some(callee.to_string());
    }
    None
}

fn lower_catch(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    let Some(body) = node.child_by_field_name("body") else {
        return;
    };
    record_catch_body(
        body,
        source,
        node.start_position().row + 1,
        None,
        &["null", "undefined", "false", "[]", "{}", "''", "\"\""],
        &["throw ", "console.", "logger.", "log."],
        facts,
    );
}

fn lower_call(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    let Some(callee_node) = node.child_by_field_name("function") else {
        return;
    };
    let callee = node_text(callee_node, source).trim();

    // `require('./local')`
    if callee == "require"
        && let Some(args) = node.child_by_field_name("arguments")
        && let Some(first) = args.named_child(0)
    {
        let spec = unquote(node_text(first, source));
        if spec.starts_with('.') {
            facts.imports.push(ImportEdge {
                spec,
                resolved: None,
                names: vec!["*".into()],
                is_type_only: false,
                line: node.start_position().row + 1,
            });
        }
    }

    // Test block detection: `test('...', () => { ... })` / `it('...', () => { ... })`.
    if facts.is_test
        && matches!(
            callee,
            "test" | "it" | "test.only" | "it.only" | "Deno.test"
        )
        && let Some(args) = node.child_by_field_name("arguments")
    {
        let mut c = args.walk();
        let named: Vec<Node<'_>> = args.named_children(&mut c).collect();
        if named.len() >= 2 {
            let label = unquote(node_text(named[0], source));
            let cb = named[named.len() - 1];
            if matches!(cb.kind(), "arrow_function" | "function_expression")
                && let Some(body) = cb.child_by_field_name("body")
            {
                let (assertion_count, has_tautology) = analyze_test_body(body, source);
                let (cognitive, max_nesting) = measure_complexity(body, source);
                let line = node.start_position().row + 1;
                let end_line = node.end_position().row + 1;
                facts.functions.push(FnDecl {
                    name: label,
                    owner_type: None,
                    line,
                    end_line,
                    params: Vec::new(),
                    body_lines: end_line.saturating_sub(line) + 1,
                    cognitive,
                    max_nesting,
                    is_exported: false,
                    is_test: true,
                    delegates_to: None,
                    mutates_state: false,
                    assertion_count,
                    has_tautology,
                });
            }
        }
    }

    // `time-in-test`: `setTimeout(..., N)` / `sleep(N)` / `delay(N)` with N > 0.
    if facts.is_test
        && !facts.uses_fake_timers
        && matches!(
            callee,
            "setTimeout" | "globalThis.setTimeout" | "window.setTimeout" | "sleep" | "delay"
        )
        && let Some(args) = node.child_by_field_name("arguments")
    {
        let delay_idx = if callee.ends_with("setTimeout") { 1 } else { 0 };
        if let Some(delay_node) = args.named_child(delay_idx) {
            let delay_txt = node_text(delay_node, source).trim();
            // Skip `setTimeout(r, 0)` microtask/macrotask yields.
            if delay_txt != "0" {
                facts.time_calls.push(TimeCall {
                    line: node.start_position().row + 1,
                    col: node.start_position().column + 1,
                    callee: format!("{callee}({delay_txt})"),
                });
            }
        }
    }
}

fn lower_member(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    let Some(obj) = node.child_by_field_name("object") else {
        return;
    };
    let Some(prop) = node.child_by_field_name("property") else {
        return;
    };
    let receiver = node_text(obj, source).trim();
    let field = node_text(prop, source).trim();
    if receiver == "this" || receiver.is_empty() || field.is_empty() {
        return;
    }
    // Skip method calls (`obj.foo()`) — we only track field accesses (`obj.field`).
    if node.parent().is_some_and(|p| {
        p.kind() == "call_expression" && p.child_by_field_name("function").is_some_and(|f| f == node)
    }) {
        return;
    }
    record_private_field(
        receiver,
        field,
        &["this"],
        node.start_position().row + 1,
        facts,
    );
}

fn check_as_escape(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    let line = node.start_position().row + 1;
    let col = node.start_position().column + 1;
    if let Some(ty) = node.named_child(1) {
        let ty_txt = node_text(ty, source).trim();
        if ty_txt == "any" {
            facts.escape_hatches.push(EscapeHatch {
                line,
                col,
                kind: "`as any`",
            });
            return;
        }
    }
    // Double cast `x as unknown as T`.
    if let Some(inner) = node.named_child(0)
        && inner.kind() == "as_expression"
        && inner
            .named_child(1)
            .is_some_and(|t| node_text(t, source).trim() == "unknown")
    {
        facts.escape_hatches.push(EscapeHatch {
            line,
            col,
            kind: "`as unknown as` double cast",
        });
    }
}

fn is_inside_as_any(node: Node<'_>) -> bool {
    node.parent().is_some_and(|p| p.kind() == "as_expression")
}

fn is_catch_param_any(node: Node<'_>) -> bool {
    let mut cur = node.parent();
    while let Some(p) = cur {
        if p.kind() == "catch_clause" {
            return true;
        }
        if matches!(p.kind(), "statement_block" | "function_declaration") {
            return false;
        }
        cur = p.parent();
    }
    false
}

fn unquote(s: &str) -> String {
    s.trim()
        .trim_matches(|c| c == '\'' || c == '"' || c == '`')
        .to_string()
}
