mod support;
#[path = "support/variant.rs"]
mod variant;

use variant::{Variants, assert_variant_survival};

#[test]
fn prototype_pollution_key_survives_path_writer_extraction() {
    let body = "  let node = root
  for (const key of keys.slice(0, -1)) {
    node = node[key]
  }
  node[keys[keys.length - 1]] = {}";
    let tree = "interface Tree { [key: string]: Tree }";
    let inline = format!(
        "{tree}
export function update(root: Tree) {{
  const keys = location.hash.slice(1).split('.')
{body}
}}
"
    );
    let alpha_renamed = "interface Branch { [name: string]: Branch }
export function insert(target: Branch) {
  const parts = location.hash.slice(1).split('.')
  let cursor = target
  for (const part of parts.slice(0, -1)) {
    cursor = cursor[part]
  }
  cursor[parts[parts.length - 1]] = {}
}
";
    let helper = format!("{tree}\nfunction write(root: Tree, keys: string[]) {{\n{body}\n}}\n");
    let caller = "export function update(root: Parameters<typeof write>[0]) {
  write(root, location.hash.slice(1).split('.'))
}
";
    let hardened = inline.replace("    node = node[key]", "    if (!Object.hasOwn(node, key)) return\n    node = node[key]");
    assert_variant_survival(
        "prototype-pollution-key",
        Variants { inline: &inline, alpha_renamed, helper_name: "write", helper: &helper, caller, hardened: &hardened },
    );
}
