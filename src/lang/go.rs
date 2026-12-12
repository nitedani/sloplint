use crate::ir::{ExportDecl, FileFacts, FnDecl, TimeCall};
use crate::lang::{analyze_test_body, measure_complexity, node_text, push_star_import};
use tree_sitter::{Node, Tree};

pub fn lower(tree: &Tree, source: &str, facts: &mut FileFacts) {
    walk_node(tree.root_node(), source, facts);
}

fn walk_node(node: Node<'_>, source: &str, facts: &mut FileFacts) {
    match node.kind() {
        "import_spec" => {
            if let Some(p) = node.child_by_field_name("path") {
                let spec = node_text(p, source).trim().trim_matches('"').to_string();
                push_star_import(facts, spec, node.start_position().row + 1);
            }
            return;
        }
        "type_spec" => {
            if let Some(n) = node.child_by_field_name("name") {
                let name = node_text(n, source).to_string();
                let exported = name.chars().next().is_some_and(|c| c.is_uppercase());
                let line = node.start_position().row + 1;
                if exported {
                    facts.exports.push(ExportDecl {
                        name: name.clone(),
                        kind: "type",
                        line,
                        is_reexport: false,
                    });
                }
            }
        }
        "function_declaration" | "method_declaration" => {
            if let Some(f) = lower_fn(node, source, facts.is_test) {
                if f.is_exported && f.owner_type.is_none() && !f.is_test {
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
            if facts.is_test
                && let Some(fn_node) = node.child_by_field_name("function")
                && node_text(fn_node, source).trim() == "time.Sleep"
            {
                facts.time_calls.push(TimeCall {
                    line: node.start_position().row + 1,
                    col: node.start_position().column + 1,
                    callee: "time.Sleep".into(),
                });
            }
        }
        _ => {}
    }

    let mut c = node.walk();
    for ch in node.children(&mut c) {
        walk_node(ch, source, facts);
    }
}

fn lower_fn(node: Node<'_>, source: &str, file_is_test: bool) -> Option<FnDecl> {
    let body = node.child_by_field_name("body")?;
    let name = node
        .child_by_field_name("name")
        .map(|n| node_text(n, source).to_string())
        .unwrap_or_default();
    let owner_type = node
        .child_by_field_name("receiver")
        .map(|n| node_text(n, source).to_string());
    let line = node.start_position().row + 1;
    let end_line = node.end_position().row + 1;
    let is_test = file_is_test && name.starts_with("Test");
    let is_exported = name.chars().next().is_some_and(|c| c.is_uppercase()) && !is_test;
    let (cognitive, max_nesting) = measure_complexity(body, source);
    let (assertion_count, has_tautology) = if is_test {
        analyze_test_body(body, source)
    } else {
        (0, false)
    };
    Some(FnDecl {
        name,
        owner_type,
        line,
        end_line,
        params: Vec::new(),
        body_lines: end_line.saturating_sub(line) + 1,
        cognitive,
        max_nesting,
        is_exported,
        is_test,
        delegates_to: None,
        mutates_state: false,
        assertion_count,
        has_tautology,
    })
}
