use crate::ir::{ExportDecl, FileFacts, FnDecl, ImportEdge, TimeCall};
use crate::lang::{
    build_fn_decl, field_text, node_text, push_star_import, record_catch_body, record_private_field,
};
use tree_sitter::{Node, Tree};

pub fn lower(tree: &Tree, source: &str, facts: &mut FileFacts) {
    walk_node(tree.root_node(), source, facts, None, true);
}

fn walk_node(
    node: Node<'_>,
    source: &str,
    facts: &mut FileFacts,
    owner_type: Option<&str>,
    top_level: bool,
) {
    match node.kind() {
        "import_statement" => {
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                let spec = node_text(ch, source)
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .to_string();
                push_star_import(facts, spec, node.start_position().row + 1);
            }
            return;
        }
        "import_from_statement" => {
            let module = node
                .child_by_field_name("module_name")
                .map(|n| node_text(n, source).to_string())
                .unwrap_or_default();
            if !module.is_empty() {
                let mut names = Vec::new();
                let mut c = node.walk();
                for ch in node.children_by_field_name("name", &mut c) {
                    names.push(node_text(ch, source).to_string());
                }
                facts.imports.push(ImportEdge {
                    spec: module,
                    resolved: None,
                    names,
                    is_type_only: false,
                    line: node.start_position().row + 1,
                });
            }
            return;
        }
        "class_definition" => {
            let name = node
                .child_by_field_name("name")
                .map(|n| node_text(n, source).to_string())
                .unwrap_or_default();
            if !name.is_empty() {
                if top_level && !name.starts_with('_') {
                    facts.exports.push(ExportDecl {
                        name: name.clone(),
                        kind: "class",
                        line: node.start_position().row + 1,
                        is_reexport: false,
                    });
                }
                let mut c = node.walk();
                for ch in node.children(&mut c) {
                    walk_node(ch, source, facts, Some(&name), false);
                }
                return;
            }
        }
        "function_definition" => {
            if let Some(f) = lower_fn(node, source, owner_type, top_level, facts.is_test) {
                if top_level && !f.name.starts_with('_') && !f.is_test {
                    facts.exports.push(ExportDecl {
                        name: f.name.clone(),
                        kind: "function",
                        line: f.line,
                        is_reexport: false,
                    });
                }
                facts.functions.push(f);
            }
        }
        "except_clause" => {
            lower_except(node, source, facts);
        }
        "call" => {
            lower_call(node, source, facts);
        }
        "attribute" => {
            lower_attr(node, source, facts);
        }
        _ => {}
    }

    let next_top = top_level && matches!(node.kind(), "module" | "decorated_definition");
    let mut c = node.walk();
    for ch in node.children(&mut c) {
        walk_node(ch, source, facts, owner_type, next_top);
    }
}

fn lower_fn(
    node: Node<'_>,
    source: &str,
    owner_type: Option<&str>,
    top_level: bool,
    file_is_test: bool,
) -> Option<FnDecl> {
    let body = node.child_by_field_name("body")?;
    let name = field_text(node, "name", source);
    let params = extract_params(node, source);
    let delegates_to = detect_identity_wrapper(body, &params, source);
    Some(build_fn_decl(
        node,
        body,
        source,
        name.clone(),
        owner_type,
        params,
        top_level && !name.starts_with('_'),
        file_is_test && name.starts_with("test_"),
        delegates_to,
        "self",
    ))
}

fn extract_params(node: Node<'_>, source: &str) -> Vec<String> {
    let mut params = Vec::new();
    let Some(plist) = node.child_by_field_name("parameters") else {
        return params;
    };
    let mut c = plist.walk();
    for ch in plist.named_children(&mut c) {
        let p = match ch.kind() {
            "identifier" => node_text(ch, source),
            "typed_parameter" | "default_parameter" | "typed_default_parameter" => ch
                .named_child(0)
                .map(|n| node_text(n, source))
                .unwrap_or(""),
            _ => "",
        };
        let clean = p.trim();
        if !clean.is_empty() && clean != "self" && clean != "cls" {
            params.push(clean.to_string());
        }
    }
    params
}

fn detect_identity_wrapper(body: Node<'_>, params: &[String], source: &str) -> Option<String> {
    if params.is_empty() {
        return None;
    }
    let stmts: Vec<Node<'_>> = {
        let mut c = body.walk();
        body.named_children(&mut c)
            .filter(|n| !n.kind().contains("comment") && n.kind() != "expression_statement")
            .collect()
    };
    if stmts.len() != 1 || stmts[0].kind() != "return_statement" {
        return None;
    }
    let expr = stmts[0].named_child(0)?;
    if expr.kind() != "call" {
        return None;
    }
    let callee = node_text(expr.child_by_field_name("function")?, source).trim();
    if callee.is_empty() || callee.starts_with("self.") || callee.starts_with("super(") {
        return None;
    }
    let args_node = expr.child_by_field_name("arguments")?;
    let args: Vec<String> = {
        let mut c = args_node.walk();
        args_node
            .named_children(&mut c)
            .map(|a| node_text(a, source).trim().to_string())
            .collect()
    };
    if args == params {
        Some(callee.to_string())
    } else {
        None
    }
}

fn lower_except(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    let Some(block) = (0..node.named_child_count())
        .filter_map(|i| node.named_child(i))
        .find(|n| n.kind() == "block")
    else {
        return;
    };
    record_catch_body(
        block,
        source,
        node.start_position().row + 1,
        Some("pass_statement"),
        &["None", "False", "[]", "{}", "''", "\"\""],
        &["raise", "log", "print("],
        facts,
    );
}

fn lower_call(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    if !facts.is_test || facts.uses_fake_timers {
        return;
    }
    let Some(fn_node) = node.child_by_field_name("function") else {
        return;
    };
    let callee = node_text(fn_node, source).trim();
    if matches!(callee, "time.sleep" | "asyncio.sleep" | "sleep")
        && let Some(args) = node.child_by_field_name("arguments")
        && let Some(first) = args.named_child(0)
        && node_text(first, source).trim() != "0"
    {
        facts.time_calls.push(TimeCall {
            line: node.start_position().row + 1,
            col: node.start_position().column + 1,
            callee: format!("{callee}({})", node_text(first, source).trim()),
        });
    }
}

fn lower_attr(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    let Some(obj) = node.child_by_field_name("object") else {
        return;
    };
    let Some(attr) = node.child_by_field_name("attribute") else {
        return;
    };
    record_private_field(
        node_text(obj, source).trim(),
        node_text(attr, source).trim(),
        &["self", "cls"],
        node.start_position().row + 1,
        facts,
    );
}
