use crate::ir::{ExportDecl, FileFacts, FnDecl, ImportEdge, TimeCall};
use crate::lang::{build_fn_decl, field_text, node_text};
use tree_sitter::{Node, Tree};

pub fn lower(tree: &Tree, source: &str, facts: &mut FileFacts) {
    walk_node(tree.root_node(), source, facts, None, false);
}

fn walk_node(
    node: Node<'_>,
    source: &str,
    facts: &mut FileFacts,
    owner_type: Option<&str>,
    in_cfg_test: bool,
) {
    match node.kind() {
        "use_declaration" => {
            let txt = node_text(node, source);
            let spec = txt
                .trim()
                .trim_start_matches("pub ")
                .trim_start_matches("use ")
                .trim_end_matches(';')
                .trim();
            if spec.starts_with("crate::")
                || spec.starts_with("super::")
                || spec.starts_with("self::")
            {
                let base = spec.split('{').next().unwrap_or(spec).trim_end_matches("::");
                facts.imports.push(ImportEdge {
                    spec: base.to_string(),
                    resolved: None,
                    names: vec!["*".into()],
                    is_type_only: false,
                    line: node.start_position().row + 1,
                });
            }
            return;
        }
        "mod_item" => {
            let in_test_mod = in_cfg_test || has_cfg_test_attr(node, source);
            let mut c = node.walk();
            for ch in node.children(&mut c) {
                walk_node(ch, source, facts, owner_type, in_test_mod);
            }
            return;
        }
        "impl_item" => {
            let ty = node
                .child_by_field_name("type")
                .map(|n| node_text(n, source).to_string());
            let mut c = node.walk();
            for ch in node.children(&mut c) {
                walk_node(ch, source, facts, ty.as_deref(), in_cfg_test);
            }
            return;
        }
        "struct_item" | "enum_item" | "trait_item" => {
            let is_pub = is_pub_item(node, source);
            if let Some(n) = node.child_by_field_name("name") {
                let name = node_text(n, source).to_string();
                let line = node.start_position().row + 1;
                if is_pub && !in_cfg_test {
                    facts.exports.push(ExportDecl {
                        name: name.clone(),
                        kind: node.kind().trim_end_matches("_item"),
                        line,
                        is_reexport: false,
                    });
                }
            }
        }
        "function_item" => {
            if let Some(f) = lower_fn(node, source, owner_type, in_cfg_test || facts.is_test) {
                if f.is_exported && owner_type.is_none() && !f.is_test {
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
        "call_expression" => {
            if (facts.is_test || in_cfg_test)
                && !facts.uses_fake_timers
                && let Some(fn_node) = node.child_by_field_name("function")
            {
                let callee = node_text(fn_node, source).trim();
                if matches!(
                    callee,
                    "thread::sleep" | "std::thread::sleep" | "tokio::time::sleep"
                ) {
                    facts.time_calls.push(TimeCall {
                        line: node.start_position().row + 1,
                        col: node.start_position().column + 1,
                        callee: callee.to_string(),
                    });
                }
            }
        }
        _ => {}
    }

    let mut c = node.walk();
    for ch in node.children(&mut c) {
        walk_node(ch, source, facts, owner_type, in_cfg_test);
    }
}

fn is_pub_item(node: Node<'_>, source: &str) -> bool {
    let mut c = node.walk();
    node.children(&mut c)
        .any(|ch| ch.kind() == "visibility_modifier" && node_text(ch, source).trim() == "pub")
}

fn has_cfg_test_attr(node: Node<'_>, source: &str) -> bool {
    let mut prev = node.prev_sibling();
    while let Some(p) = prev {
        if p.kind() == "attribute_item" {
            let t = node_text(p, source);
            if t.contains("cfg(test)") {
                return true;
            }
            prev = p.prev_sibling();
        } else {
            break;
        }
    }
    false
}

fn has_test_attr(node: Node<'_>, source: &str) -> bool {
    let mut prev = node.prev_sibling();
    while let Some(p) = prev {
        if p.kind() == "attribute_item" {
            let t = node_text(p, source);
            if t.contains("#[test]") || t.contains("::test]") {
                return true;
            }
            prev = p.prev_sibling();
        } else {
            break;
        }
    }
    false
}

fn lower_fn(
    node: Node<'_>,
    source: &str,
    owner_type: Option<&str>,
    in_test_scope: bool,
) -> Option<FnDecl> {
    let body = node.child_by_field_name("body")?;
    let is_test = has_test_attr(node, source);
    Some(build_fn_decl(
        node,
        body,
        source,
        field_text(node, "name", source),
        owner_type,
        extract_params(node, source),
        is_pub_item(node, source) && !in_test_scope && !is_test,
        is_test,
        None,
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
        if ch.kind() == "parameter"
            && let Some(pat) = ch.child_by_field_name("pattern")
        {
            params.push(node_text(pat, source).trim().to_string());
        }
    }
    params
}
