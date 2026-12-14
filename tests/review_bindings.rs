//! End-to-end integration tests for `--study bindings` (Tree-Shaker Array-Destructuring Binding
//! Elision Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const NUXT_BUGGY_7AE7B0220: &str = r#"
interface AstNode {
  type: string
  start: number
  end: number
  name?: string
  declarations?: Array<{ id: AstNode }>
  elements?: Array<AstNode | null>
  properties?: Array<{ type: string; value: AstNode; start: number; end: number }>
  left?: AstNode
}
interface MagicString {
  remove(start: number, end: number): void
}
declare function walk(ast: AstNode, opts: { enter(node: AstNode): void }): void

export function removeVariableDeclarator(
  codeAst: AstNode,
  name: string,
  magicString: MagicString,
  removedNodes: WeakSet<AstNode>,
) {
  walk(codeAst, {
    enter(node) {
      if (node.type !== 'VariableDeclaration') { return }
      for (const declarator of node.declarations ?? []) {
        const toRemove = findMatchingPatternToRemove(declarator.id, node, name, removedNodes)
        if (toRemove) {
          magicString.remove(toRemove.start, toRemove.end + 1)
          removedNodes.add(toRemove)
        }
      }
    },
  })
}

function findMatchingPatternToRemove(
  node: AstNode,
  toRemoveIfMatched: AstNode,
  name: string,
  removedNodeSet: WeakSet<AstNode>,
): AstNode | undefined {
  if (node.type === 'Identifier') {
    if (node.name === name) { return toRemoveIfMatched }
  } else if (node.type === 'ArrayPattern') {
    const elements = (node.elements ?? []).filter((e): e is AstNode => e !== null && !removedNodeSet.has(e))
    for (const element of elements) {
      const matched = findMatchingPatternToRemove(element, elements.length > 1 ? element : toRemoveIfMatched, name, removedNodeSet)
      if (matched) { return matched }
    }
  } else if (node.type === 'ObjectPattern') {
    const properties = (node.properties ?? []).filter(e => e.type === 'Property' && !removedNodeSet.has(e))
    for (const property of properties) {
      const nodeToRemove = properties.length < 2 ? toRemoveIfMatched : property
      const matched = findMatchingPatternToRemove(property.value, nodeToRemove, name, removedNodeSet)
      if (matched) { return matched }
    }
  } else if (node.type === 'AssignmentPattern' && node.left) {
    return findMatchingPatternToRemove(node.left, toRemoveIfMatched, name, removedNodeSet)
  }
}
"#;

const NUXT_FIXED_6CBE2E461: &str = r#"
interface AstNode {
  type: string
  start: number
  end: number
  name?: string
  declarations?: Array<{ id: AstNode }>
  elements?: Array<AstNode | null>
  properties?: Array<{ type: string; value: AstNode; start: number; end: number }>
  left?: AstNode
}
interface MagicString {
  remove(start: number, end: number): void
}
declare function walk(ast: AstNode, opts: { enter(node: AstNode): void }): void

export function removeVariableDeclarator(
  codeAst: AstNode,
  name: string,
  magicString: MagicString,
  removedNodes: WeakSet<AstNode>,
) {
  walk(codeAst, {
    enter(node) {
      if (node.type !== 'VariableDeclaration') { return }
      for (const declarator of node.declarations ?? []) {
        const toRemove = findMatchingPatternToRemove(declarator.id, node, name, removedNodes)
        if (toRemove) {
          const end = toRemove.type === 'VariableDeclaration' || toRemove.type === 'Property' ? toRemove.end + 1 : toRemove.end
          magicString.remove(toRemove.start, end)
          removedNodes.add(toRemove)
        }
      }
    },
  })
}

function findMatchingPatternToRemove(
  node: AstNode,
  toRemoveIfMatched: AstNode,
  name: string,
  removedNodeSet: WeakSet<AstNode>,
): AstNode | undefined {
  if (node.type === 'Identifier') {
    if (node.name === name) { return toRemoveIfMatched }
  } else if (node.type === 'ArrayPattern') {
    const elements = (node.elements ?? []).filter((e): e is AstNode => e !== null && !removedNodeSet.has(e))
    for (const element of elements) {
      const matched = findMatchingPatternToRemove(element, elements.length > 1 ? element : toRemoveIfMatched, name, removedNodeSet)
      if (matched) { return matched }
    }
  } else if (node.type === 'ObjectPattern') {
    const properties = (node.properties ?? []).filter(e => e.type === 'Property' && !removedNodeSet.has(e))
    for (const property of properties) {
      const nodeToRemove = properties.length < 2 ? toRemoveIfMatched : property
      const matched = findMatchingPatternToRemove(property.value, nodeToRemove, name, removedNodeSet)
      if (matched) { return matched }
    }
  } else if (node.type === 'AssignmentPattern' && node.left) {
    return findMatchingPatternToRemove(node.left, toRemoveIfMatched, name, removedNodeSet)
  }
}
"#;

const OVERWRITE_AND_SLICE_BUGGY: &str = r#"
interface AstNode {
  type: string
  start: number
  end: number
  name?: string
  elements?: Array<AstNode | null>
}
interface Editor {
  overwrite(start: number, end: number, content: string): void
}

export function pruneViaOverwrite(node: AstNode, dead: Set<string>, editor: Editor, code: string) {
  if (node.type !== 'ArrayPattern') return
  for (const el of node.elements ?? []) {
    if (el && el.name && dead.has(el.name)) {
      const end = code[el.end] === ',' ? el.end + 1 : el.end
      editor.overwrite(el.start, end, '')
    }
  }
}

export function pruneViaSlice(node: AstNode, dead: Set<string>, code: string): string {
  if (node.type !== 'ArrayPattern') return code
  let out = code
  for (const el of node.elements ?? []) {
    if (el && el.name && dead.has(el.name)) {
      const nextComma = out.indexOf(',', el.end)
      out = out.slice(0, el.start) + out.slice(nextComma + 1)
    }
  }
  return out
}
"#;

const OBJECT_ONLY_CONTROL: &str = r#"
interface PropNode {
  type: string
  start: number
  end: number
  value: { name?: string }
}
interface ObjPattern {
  type: string
  properties: PropNode[]
}
interface MagicString {
  remove(start: number, end: number): void
}

export function pruneObjectProperties(node: ObjPattern, dead: Set<string>, s: MagicString) {
  if (node.type !== 'ObjectPattern') return
  for (const prop of node.properties) {
    if (prop.type === 'Property' && prop.value.name && dead.has(prop.value.name)) {
      s.remove(prop.start, prop.end + 1)
    }
  }
}
"#;

const OPAQUE_REPLACEMENT_CONTROL: &str = r#"
interface AstNode {
  type: string
  start: number
  end: number
  name?: string
  elements?: Array<AstNode | null>
}
interface MagicString {
  overwrite(start: number, end: number, replacement: string): void
}
declare function formatCustomStub(node: AstNode): string

export function rewriteArrayBindingsOpaque(node: AstNode, dead: Set<string>, s: MagicString) {
  if (node.type !== 'ArrayPattern') return
  for (const el of node.elements ?? []) {
    if (el && el.name && dead.has(el.name)) {
      s.overwrite(el.start, el.end + 1, formatCustomStub(el))
    }
  }
}
"#;

fn metric<'a>(case: &'a Value, name: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|pair| pair[0] == name)
        .unwrap_or_else(|| panic!("missing metric {name} in {case}"))[1]
        .as_str()
        .unwrap()
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

#[test]
fn nuxt_buggy_7ae7b0220_proves_99_of_99_subsets_and_201_of_300_bindings_misbound() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"nuxt-buggy","private":true,"type":"module"}"#);
    write(td.path(), "src/tree-shake.ts", NUXT_BUGGY_7AE7B0220);

    let out = slopzero(td.path(), &["--study", "bindings", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "bindings");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 case: {report}");

    let c = &cases[0];
    assert_eq!(c["study"], "bindings");
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Array subsets misbound"), "99/99");
    assert_eq!(metric(c, "Surviving bindings misbound"), "201/300");
    assert_eq!(metric(c, "Suffix-only controls ok"), "15/15");
    assert_eq!(metric(c, "Object controls ok"), "114/114");
    assert_eq!(c["input"], "const [First, Second, ] = usePair()");

    let obs = c["observations"].as_array().unwrap();
    assert!(
        obs.iter().any(|o| {
            let s = o.as_str().unwrap();
            s.contains("const [ Second, ] = usePair()") && s.contains("slot 1 to slot 0")
        }),
        "expected 2-slot witness in observations: {obs:?}"
    );
    assert!(
        obs.iter().any(|o| o.as_str().unwrap().contains("const [, Second, ] = usePair()")),
        "expected repaired elision in observations: {obs:?}"
    );
}

#[test]
fn nuxt_fixed_6cbe2e461_proves_zero_misbound_and_all_controls_ok() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"nuxt-fixed","private":true,"type":"module"}"#);
    write(td.path(), "src/tree-shake.ts", NUXT_FIXED_6CBE2E461);

    let out = slopzero(td.path(), &["--study", "bindings", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 case: {report}");

    let c = &cases[0];
    assert_eq!(c["status"], "exhaustive_within_scope");
    assert_eq!(metric(c, "Array subsets misbound"), "0/99");
    assert_eq!(metric(c, "Surviving bindings misbound"), "0/300");
    assert_eq!(metric(c, "Suffix-only controls ok"), "15/15");
    assert_eq!(metric(c, "Object controls ok"), "114/114");
}

#[test]
fn overwrite_slice_object_only_and_opaque_controls_classify_accurately() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"bindings-matrix","private":true,"type":"module"}"#);
    write(td.path(), "src/variants.ts", OVERWRITE_AND_SLICE_BUGGY);
    write(td.path(), "src/object_only.ts", OBJECT_ONLY_CONTROL);
    write(td.path(), "src/opaque.ts", OPAQUE_REPLACEMENT_CONTROL);

    let out = slopzero(td.path(), &["--study", "bindings", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 4, "expected 4 cases: {report}");

    let by_title = |needle: &str| {
        cases
            .iter()
            .find(|c| c["title"].as_str().unwrap().contains(needle))
            .unwrap_or_else(|| panic!("missing case for {needle}: {cases:?}"))
    };

    let overwrite = by_title("pruneViaOverwrite");
    assert_eq!(overwrite["status"], "witness");
    assert_eq!(metric(overwrite, "Surviving bindings misbound"), "201/300");

    let slice = by_title("pruneViaSlice");
    assert_eq!(slice["status"], "witness");
    assert_eq!(metric(slice, "Surviving bindings misbound"), "201/300");

    let obj_only = by_title("pruneObjectProperties");
    assert_eq!(obj_only["status"], "exhaustive_within_scope");
    assert_eq!(metric(obj_only, "Surviving bindings misbound"), "0/300");
    assert_eq!(metric(obj_only, "Object controls ok"), "114/114");

    let opaque = by_title("rewriteArrayBindingsOpaque");
    assert_eq!(opaque["status"], "unknown");
    assert!(opaque["unknown_reason"].as_str().is_some_and(|r| r.contains("opaque")));
}

#[test]
fn diff_highlights_regression_and_json_html_and_study_all_round_trip() {
    let td = repo(&[("src/tree-shake.ts", NUXT_FIXED_6CBE2E461)]);
    write(td.path(), "src/tree-shake.ts", NUXT_BUGGY_7AE7B0220);
    commit(td.path(), "regress to unconditional end + 1");

    let json_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "bindings", "--format", "json"]);
    assert_eq!(code(&json_out), 0, "stderr: {}", String::from_utf8_lossy(&json_out.stderr));
    let mut json_report: Value = serde_json::from_slice(&json_out.stdout).unwrap();
    let case = &json_report["cases"][0];
    assert_eq!(case["status"], "witness");
    assert!(case["headline"].as_str().unwrap().starts_with("Regression:"), "headline: {}", case["headline"]);
    assert_eq!(metric(case, "Diff vs base"), "regression: 0/300 -> 201/300 surviving bindings misbound");
    assert_eq!(case["interactive"]["kind"], "bindings");
    assert_eq!(case["interactive"]["scenarios"].as_array().unwrap().len(), 3);

    let html_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "bindings", "--format", "html"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildBindingsLab"), "report.js should contain buildBindingsLab");
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let mut html_report: Value = serde_json::from_str(embedded).unwrap();
    json_report["analysis_ms"] = serde_json::json!(0);
    json_report["study_ms"] = serde_json::json!(0);
    html_report["analysis_ms"] = serde_json::json!(0);
    html_report["study_ms"] = serde_json::json!(0);
    assert_eq!(html_report, json_report);

    let compact_out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "bindings", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    let mut compact_report: Value = serde_json::from_reader(GzDecoder::new(STANDARD.decode(gz).unwrap().as_slice())).unwrap();
    compact_report["analysis_ms"] = serde_json::json!(0);
    compact_report["study_ms"] = serde_json::json!(0);
    assert_eq!(compact_report, json_report);

    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0, "stderr: {}", String::from_utf8_lossy(&all_out.stderr));
    let all_report: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(
        all_report["cases"].as_array().unwrap().iter().any(|c| c["study"] == "bindings"),
        "expected bindings case inside --study all: {all_report}"
    );
}
