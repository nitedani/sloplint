//! End-to-end integration tests for `--study export-order`
//! (Generated Conditional Exports Order Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

struct PkgSpec<'a> {
    dir: &'a str,
    name: &'a str,
    entries: &'a [&'a str],
}

const FIVE_PACKAGES: &[PkgSpec<'_>] = &[
    // 7 conditional paths -> 14 typed decisions
    PkgSpec {
        dir: "packages/client",
        name: "@trpc/client",
        entries: &[
            "src/index.ts",
            "src/internals/index.ts",
            "src/links/httpBatchLink.ts",
            "src/links/httpLink.ts",
            "src/links/loggerLink.ts",
            "src/links/splitLink.ts",
            "src/links/wsLink.ts",
        ],
    },
    // 6 conditional paths -> 12 typed decisions
    PkgSpec {
        dir: "packages/next",
        name: "@trpc/next",
        entries: &[
            "src/index.ts",
            "src/app-dir/client.ts",
            "src/app-dir/server.ts",
            "src/app-dir/shared.ts",
            "src/ssg/index.ts",
            "src/withTRPC.tsx",
        ],
    },
    // 4 conditional paths -> 8 typed decisions
    PkgSpec {
        dir: "packages/react-query",
        name: "@trpc/react-query",
        entries: &["src/index.ts", "src/server/index.ts", "src/shared/index.ts", "src/ssg/index.ts"],
    },
    // 15 conditional paths -> 30 typed decisions
    PkgSpec {
        dir: "packages/server",
        name: "@trpc/server",
        entries: &[
            "src/index.ts",
            "src/adapters/aws-lambda/index.ts",
            "src/adapters/express.ts",
            "src/adapters/fastify/index.ts",
            "src/adapters/fetch/index.ts",
            "src/adapters/next.ts",
            "src/adapters/node-http/index.ts",
            "src/adapters/standalone.ts",
            "src/adapters/ws.ts",
            "src/http/index.ts",
            "src/observable/index.ts",
            "src/rpc/index.ts",
            "src/shared/index.ts",
            "src/unstable-core-do-not-import/index.ts",
            "src/websockets/index.ts",
        ],
    },
    // 1 conditional path -> 2 typed decisions
    PkgSpec { dir: "packages/tanstack-react-query", name: "@trpc/tanstack-react-query", entries: &["src/index.ts"] },
];

fn entry_to_subpath(raw: &str) -> String {
    if raw == "src/index.ts" {
        return ".".to_string();
    }
    let rest = raw.strip_prefix("src/").unwrap_or(raw);
    let no_ext = rest.strip_suffix(".tsx").or_else(|| rest.strip_suffix(".ts")).unwrap_or(rest);
    if let Some(dir) = no_ext.strip_suffix("/index") { format!("./{dir}") } else { format!("./{no_ext}") }
}

fn render_manifest(name: &str, entries: &[&str], types_first: bool, out_dir: &str) -> String {
    let mut lines = Vec::new();
    lines.push("{".to_string());
    lines.push(format!("  \"name\": \"{name}\","));
    lines.push("  \"version\": \"1.0.0\",".to_string());
    lines.push("  \"exports\": {".to_string());
    for entry in entries {
        let sub = entry_to_subpath(entry);
        let stem = if sub == "." { "index".to_string() } else { sub.trim_start_matches("./").to_string() };
        let (imp_a, imp_b) = if types_first {
            (format!("\"types\": \"./{out_dir}/{stem}.d.mts\""), format!("\"default\": \"./{out_dir}/{stem}.mjs\""))
        } else {
            (format!("\"default\": \"./{out_dir}/{stem}.mjs\""), format!("\"types\": \"./{out_dir}/{stem}.d.mts\""))
        };
        let (req_a, req_b) = if types_first {
            (format!("\"types\": \"./{out_dir}/{stem}.d.cts\""), format!("\"default\": \"./{out_dir}/{stem}.cjs\""))
        } else {
            (format!("\"default\": \"./{out_dir}/{stem}.cjs\""), format!("\"types\": \"./{out_dir}/{stem}.d.cts\""))
        };
        lines.push(format!("    \"{sub}\": {{"));
        lines.push(format!("      \"import\": {{ {imp_a}, {imp_b} }},"));
        lines.push(format!("      \"require\": {{ {req_a}, {req_b} }}"));
        lines.push("    },".to_string());
    }
    lines.push("    \"./package.json\": \"./package.json\"".to_string());
    lines.push("  }".to_string());
    lines.push("}".to_string());
    lines.join("\n") + "\n"
}

fn render_generator(fn_name: &str, pkg_var: &str, types_first: bool) -> String {
    let (r_imp, r_req, s_imp, s_req) = if types_first {
        (
            "types: './dist/index.d.mts',\n        default: './dist/index.mjs',",
            "types: './dist/index.d.cts',\n        default: './dist/index.cjs',",
            "types: `./dist/${rel}.d.mts`,\n        default: `./dist/${rel}.mjs`,",
            "types: `./dist/${rel}.d.cts`,\n        default: `./dist/${rel}.cjs`,",
        )
    } else {
        (
            "default: './dist/index.mjs',\n        types: './dist/index.d.mts',",
            "default: './dist/index.cjs',\n        types: './dist/index.d.cts',",
            "default: `./dist/${rel}.mjs`,\n        types: `./dist/${rel}.d.mts`,",
            "default: `./dist/${rel}.cjs`,\n        types: `./dist/${rel}.d.cts`,",
        )
    };
    format!(
        r#"declare function readManifest(): Record<string, any>;
declare function writeManifest(data: unknown): void;

export async function {fn_name}(inputs: string[]) {{
  const {pkg_var} = readManifest();
  {pkg_var}.exports = {{
    '.': {{
      import: {{
        {r_imp}
      }},
      require: {{
        {r_req}
      }},
    }},
    './package.json': './package.json',
  }};
  for (const input of inputs) {{
    if (input !== 'src/index.ts') {{
      const parts = input.split('/').slice(1);
      const rel = parts.at(-1) === 'index.ts'
        ? parts.slice(0, -1).join('/')
        : parts.join('/').replace(/\.(ts|tsx)$/, '');
      {pkg_var}.exports[`./${{rel}}`] = {{
        import: {{
          {s_imp}
        }},
        require: {{
          {s_req}
        }},
      }};
    }}
  }}
  writeManifest({pkg_var});
}}
"#
    )
}

fn render_build_config(import_path: &str, fn_name: &str, var_name: &str, entries: &[&str]) -> String {
    let items = entries.iter().map(|e| format!("'{e}'")).collect::<Vec<_>>().join(", ");
    format!(
        r#"import {{ {fn_name} }} from '{import_path}';

export const {var_name} = [{items}];

export default {{
  entry: {var_name},
  onSuccess: async () => {{
    await {fn_name}({var_name});
  }},
}};
"#
    )
}

struct WorkspaceOpts<'a> {
    manifest_types_first: bool,
    gen_types_first: bool,
    out_dir: &'a str,
    gen_path: &'a str,
    gen_fn: &'a str,
    cfg_name: &'a str,
    pkg_prefix: Option<&'a str>,
}

impl<'a> WorkspaceOpts<'a> {
    fn standard(manifest_types_first: bool, gen_types_first: bool) -> Self {
        Self {
            manifest_types_first,
            gen_types_first,
            out_dir: "dist",
            gen_path: "scripts/entrypoints.ts",
            gen_fn: "generateExports",
            cfg_name: "tsdown.config.ts",
            pkg_prefix: None,
        }
    }
}

fn write_workspace(root: &Path, opts: &WorkspaceOpts<'_>) {
    write(root, "package.json", r#"{"name":"monorepo","private":true}"#);
    write(
        root,
        opts.gen_path,
        &render_generator(opts.gen_fn, if opts.pkg_prefix.is_some() { "manifest" } else { "pkg" }, opts.gen_types_first),
    );
    let import_spec = format!("../../{}", opts.gen_path.strip_suffix(".ts").unwrap_or(opts.gen_path));
    for spec in FIVE_PACKAGES {
        let name = match opts.pkg_prefix {
            Some(prefix) => spec.name.replace("@trpc/", prefix),
            None => spec.name.to_string(),
        };
        let manifest_path = format!("{}/package.json", spec.dir);
        let cfg_path = format!("{}/{}", spec.dir, opts.cfg_name);
        write(root, &manifest_path, &render_manifest(&name, spec.entries, opts.manifest_types_first, opts.out_dir));
        write(
            root,
            &cfg_path,
            &render_build_config(&import_spec, opts.gen_fn, if opts.pkg_prefix.is_some() { "sources" } else { "input" }, spec.entries),
        );
    }
}

fn run_export_order(root: &Path, extra: &[&str]) -> Value {
    let mut args = vec!["--study", "export-order", "--format", "json"];
    args.extend_from_slice(extra);
    let out = slopzero(root, &args);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("valid JSON report")
}

fn metric<'a>(case: &'a Value, key: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|pair| pair[0].as_str() == Some(key))
        .and_then(|pair| pair[1].as_str())
        .unwrap_or_else(|| panic!("missing metric `{key}` in {}", case["summary_metrics"]))
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

#[test]
fn five_package_parent_proves_66_shadowed_and_fixed_proves_0_shadowed() {
    // 1. Parent (broken): default before types in manifests and generator.
    let td_parent = TempDir::new().unwrap();
    write_workspace(td_parent.path(), &WorkspaceOpts::standard(false, false));
    let parent_report = run_export_order(td_parent.path(), &[]);
    assert_eq!(parent_report["study"], "export-order");
    let cases = parent_report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 grouped generator case: {parent_report}");
    let c = &cases[0];
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Packages"), "5");
    assert_eq!(metric(c, "Conditional subpaths"), "33");
    assert_eq!(metric(c, "Shadowed branches"), "66/66");
    assert_eq!(metric(c, "Runtime-only controls"), "66/66 select default");
    assert_eq!(metric(c, "Generator sites"), "4/4 shadowing");
    assert_eq!(metric(c, "Regeneration disagreements"), "0 across 0/4 generator sites");
    assert_eq!(metric(c, "Shortest witness"), "@trpc/client `.` {import, types}");

    let obs: Vec<&str> = c["observations"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect();
    // Per-package counts: 14 / 12 / 8 / 30 / 2.
    assert!(obs.iter().any(|l| l.contains("@trpc/client") && l.contains("14/14 shadowed")), "{obs:?}");
    assert!(obs.iter().any(|l| l.contains("@trpc/next") && l.contains("12/12 shadowed")), "{obs:?}");
    assert!(obs.iter().any(|l| l.contains("@trpc/react-query") && l.contains("8/8 shadowed")), "{obs:?}");
    assert!(obs.iter().any(|l| l.contains("@trpc/server") && l.contains("30/30 shadowed")), "{obs:?}");
    assert!(obs.iter().any(|l| l.contains("@trpc/tanstack-react-query") && l.contains("2/2 shadowed")), "{obs:?}");
    // Generator site coverage: 5 root import, 5 root require, 28 subpath import, 28 subpath require.
    assert!(obs.iter().any(|l| l.contains("root `.` -> import): governs 5 typed decision")), "{obs:?}");
    assert!(obs.iter().any(|l| l.contains("root `.` -> require): governs 5 typed decision")), "{obs:?}");
    assert!(obs.iter().any(|l| l.contains("dynamic subpath -> import): governs 28 typed decision")), "{obs:?}");
    assert!(obs.iter().any(|l| l.contains("dynamic subpath -> require): governs 28 typed decision")), "{obs:?}");
    // TypeScript extension-substitution caveat explicitly stated.
    assert!(obs.iter().any(|l| l.contains("TypeScript extension substitution") && l.contains("66/66")), "{obs:?}");

    // 2. Fixed (clean): types before default in manifests and generator.
    let td_fixed = TempDir::new().unwrap();
    write_workspace(td_fixed.path(), &WorkspaceOpts::standard(true, true));
    let fixed_report = run_export_order(td_fixed.path(), &[]);
    let fc = &fixed_report["cases"][0];
    assert_eq!(fc["status"], "exhaustive_within_scope");
    assert_eq!(metric(fc, "Shadowed branches"), "0/66");
    assert_eq!(metric(fc, "Runtime-only controls"), "66/66 select default");
    assert_eq!(metric(fc, "Generator sites"), "0/4 shadowing");
    assert_eq!(metric(fc, "Regeneration disagreements"), "0 across 0/4 generator sites");
}

#[test]
fn regeneration_drift_control_proves_0_shadowed_and_66_disagreements_across_4_sites() {
    // Fixed manifests + old generator -> 0 shadowed right now, 66 disagreements across 4/4 sites.
    let td = TempDir::new().unwrap();
    write_workspace(td.path(), &WorkspaceOpts::standard(true, false));
    let report = run_export_order(td.path(), &[]);
    let c = &report["cases"][0];
    assert_eq!(c["status"], "witness", "{c}");
    assert_eq!(metric(c, "Shadowed branches"), "0/66");
    assert_eq!(metric(c, "Generator sites"), "4/4 shadowing");
    assert_eq!(metric(c, "Regeneration disagreements"), "66 across 4/4 generator sites");
    assert_eq!(metric(c, "Shortest drift witness"), "@trpc/client `.` {import, types}");
    assert!(c["headline"].as_str().unwrap().contains("Producer-template drift"), "{}", c["headline"]);
}

#[test]
fn single_swap_relocated_dirs_and_renamed_identifiers_controls() {
    // 1. Single-swap control: swap 1 fixed manifest branch -> 1 shadowed, 1 disagreement.
    let td_swap = TempDir::new().unwrap();
    write_workspace(td_swap.path(), &WorkspaceOpts::standard(true, true));
    let client_pkg = td_swap.path().join("packages/client/package.json");
    let orig = std::fs::read_to_string(&client_pkg).unwrap();
    let swapped = orig.replacen(
        r#""import": { "types": "./dist/index.d.mts", "default": "./dist/index.mjs" }"#,
        r#""import": { "default": "./dist/index.mjs", "types": "./dist/index.d.mts" }"#,
        1,
    );
    assert_ne!(orig, swapped);
    std::fs::write(&client_pkg, swapped).unwrap();
    let swap_report = run_export_order(td_swap.path(), &[]);
    let sc = &swap_report["cases"][0];
    assert_eq!(sc["status"], "witness", "{sc}");
    assert_eq!(metric(sc, "Shadowed branches"), "1/66");
    assert_eq!(metric(sc, "Generator sites"), "0/4 shadowing");
    assert_eq!(metric(sc, "Regeneration disagreements"), "1 across 1/4 generator sites");

    // 2. Relocated output directories (`./dist/` -> `./built/`) preserve exact order verdict.
    let td_reloc = TempDir::new().unwrap();
    write_workspace(td_reloc.path(), &WorkspaceOpts { out_dir: "built", ..WorkspaceOpts::standard(true, true) });
    let reloc_report = run_export_order(td_reloc.path(), &[]);
    let rc = &reloc_report["cases"][0];
    assert_eq!(rc["status"], "exhaustive_within_scope", "{rc}");
    assert_eq!(metric(rc, "Shadowed branches"), "0/66");
    assert_eq!(metric(rc, "Regeneration disagreements"), "0 across 0/4 generator sites");

    // 3. Renamed files, imports, generator function, and packages preserve exact verdicts.
    let td_ren_bad = TempDir::new().unwrap();
    write_workspace(
        td_ren_bad.path(),
        &WorkspaceOpts {
            manifest_types_first: false,
            gen_types_first: false,
            out_dir: "dist",
            gen_path: "scripts/emit_manifest_map.ts",
            gen_fn: "writeExportMap",
            cfg_name: "bundler.config.ts",
            pkg_prefix: Some("@acme/"),
        },
    );
    let ren_bad = run_export_order(td_ren_bad.path(), &[]);
    assert_eq!(ren_bad["cases"][0]["status"], "witness");
    assert_eq!(metric(&ren_bad["cases"][0], "Shadowed branches"), "66/66");
    assert_eq!(metric(&ren_bad["cases"][0], "Generator sites"), "4/4 shadowing");

    let td_ren_ok = TempDir::new().unwrap();
    write_workspace(
        td_ren_ok.path(),
        &WorkspaceOpts {
            manifest_types_first: true,
            gen_types_first: true,
            out_dir: "dist",
            gen_path: "scripts/emit_manifest_map.ts",
            gen_fn: "writeExportMap",
            cfg_name: "bundler.config.ts",
            pkg_prefix: Some("@acme/"),
        },
    );
    let ren_ok = run_export_order(td_ren_ok.path(), &[]);
    assert_eq!(ren_ok["cases"][0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&ren_ok["cases"][0], "Shadowed branches"), "0/66");
}

#[test]
fn spread_duplicate_key_and_unresolved_import_emit_unknown_while_preserving_direct_witness() {
    // 1. Spread in generator template: broken manifest keeps direct Witness + unknown producer; clean manifest -> Unknown.
    let spread_gen = r#"declare function readManifest(): Record<string, any>;
declare const extraConds: Record<string, string>;
export async function generateExports(_inputs: string[]) {
  const pkg = readManifest();
  pkg.exports = {
    '.': {
      import: { ...extraConds, types: './dist/index.d.mts', default: './dist/index.mjs' },
      require: { types: './dist/index.d.cts', default: './dist/index.cjs' },
    },
  };
}
"#;
    let td_sp_bad = TempDir::new().unwrap();
    write(td_sp_bad.path(), "scripts/gen.ts", spread_gen);
    write(td_sp_bad.path(), "packages/a/package.json", &render_manifest("@demo/a", &["src/index.ts"], false, "dist"));
    write(
        td_sp_bad.path(),
        "packages/a/tsdown.config.ts",
        &render_build_config("../../scripts/gen", "generateExports", "input", &["src/index.ts"]),
    );
    let sp_bad = run_export_order(td_sp_bad.path(), &[]);
    let c_bad = &sp_bad["cases"][0];
    assert_eq!(c_bad["status"], "witness", "direct artifact witness must be preserved: {c_bad}");
    assert_eq!(metric(c_bad, "Shadowed branches"), "2/2");
    assert!(metric(c_bad, "Producer linkage").contains("unknown"), "{c_bad}");
    assert!(c_bad["unknown_reason"].as_str().unwrap_or("").contains("spread"), "{c_bad}");

    let td_sp_ok = TempDir::new().unwrap();
    write(td_sp_ok.path(), "scripts/gen.ts", spread_gen);
    write(td_sp_ok.path(), "packages/a/package.json", &render_manifest("@demo/a", &["src/index.ts"], true, "dist"));
    write(
        td_sp_ok.path(),
        "packages/a/tsdown.config.ts",
        &render_build_config("../../scripts/gen", "generateExports", "input", &["src/index.ts"]),
    );
    let sp_ok = run_export_order(td_sp_ok.path(), &[]);
    assert_eq!(sp_ok["cases"][0]["status"], "unknown", "{sp_ok}");
    assert!(sp_ok["cases"][0]["unknown_reason"].as_str().unwrap_or("").contains("spread"), "{sp_ok}");

    // 2. Duplicate key in generator template: broken manifest preserves direct Witness; clean -> Unknown.
    let dup_gen = r#"declare function readManifest(): Record<string, any>;
export async function generateExports(_inputs: string[]) {
  const pkg = readManifest();
  pkg.exports = {
    '.': {
      import: { types: './dist/index.d.mts', default: './dist/index.mjs', default: './dist/alt.mjs' },
      require: { types: './dist/index.d.cts', default: './dist/index.cjs' },
    },
  };
}
"#;
    let td_dup_gen = TempDir::new().unwrap();
    write(td_dup_gen.path(), "scripts/gen.ts", dup_gen);
    write(td_dup_gen.path(), "packages/a/package.json", &render_manifest("@demo/a", &["src/index.ts"], false, "dist"));
    write(
        td_dup_gen.path(),
        "packages/a/tsdown.config.ts",
        &render_build_config("../../scripts/gen", "generateExports", "input", &["src/index.ts"]),
    );
    let dup_gen_rep = run_export_order(td_dup_gen.path(), &[]);
    assert_eq!(dup_gen_rep["cases"][0]["status"], "witness");
    assert!(dup_gen_rep["cases"][0]["unknown_reason"].as_str().unwrap_or("").contains("duplicate key"), "{dup_gen_rep}");

    // 3. Duplicate key in JSON package.json#exports -> Unknown.
    let td_dup_json = TempDir::new().unwrap();
    write(
        td_dup_json.path(),
        "package.json",
        r#"{
  "name": "@demo/dup-json",
  "exports": {
    ".": {
      "import": { "types": "./dist/a.d.mts", "types": "./dist/b.d.mts", "default": "./dist/a.mjs" }
    }
  }
}
"#,
    );
    let dup_json_rep = run_export_order(td_dup_json.path(), &[]);
    assert_eq!(dup_json_rep["cases"][0]["status"], "unknown", "{dup_json_rep}");
    assert!(dup_json_rep["cases"][0]["unknown_reason"].as_str().unwrap_or("").contains("duplicate key"), "{dup_json_rep}");

    // 4. Unresolved generator import: broken manifest preserves direct Witness + unknown producer.
    let td_unres = TempDir::new().unwrap();
    write(td_unres.path(), "packages/a/package.json", &render_manifest("@demo/a", &["src/index.ts"], false, "dist"));
    write(
        td_unres.path(),
        "packages/a/tsdown.config.ts",
        &render_build_config("../../scripts/does-not-exist", "generateExports", "input", &["src/index.ts"]),
    );
    let unres_rep = run_export_order(td_unres.path(), &[]);
    assert_eq!(unres_rep["cases"][0]["status"], "witness", "{unres_rep}");
    assert_eq!(metric(&unres_rep["cases"][0], "Shadowed branches"), "2/2");
    assert!(unres_rep["cases"][0]["unknown_reason"].as_str().unwrap_or("").contains("unresolved generator import"), "{unres_rep}");
}

#[test]
fn diff_contrast_witness_replay_formats_and_thread_determinism() {
    let td = repo(&[("README.md", "# test\n")]);
    write_workspace(td.path(), &WorkspaceOpts::standard(false, false));
    commit(td.path(), "parent-shadowed-exports");

    write_workspace(td.path(), &WorkspaceOpts::standard(true, true));
    commit(td.path(), "fix-export-order");

    // 1. `--diff HEAD~1..HEAD --study export-order` contrast + witness replay.
    let diff_report = run_export_order(td.path(), &["--diff", "HEAD~1..HEAD"]);
    assert!(diff_report["base"].is_string() && diff_report["head"].is_string(), "{diff_report}");
    let dc = &diff_report["cases"][0];
    assert_eq!(dc["status"], "exhaustive_within_scope", "{dc}");
    assert!(metric(dc, "Diff contrast").contains("resolved: shadowed branches 66/66 -> 0/66"), "{dc}");
    let obs: Vec<&str> = dc["observations"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect();
    assert!(
        obs.iter().any(|l| l.contains("Replayed base witness") && l.contains("import.types")),
        "expected base witness replay observation: {obs:?}"
    );

    // 2. Text / JSON / HTML / compact HTML round-trip + `--study all` inclusion.
    let text_out = slopzero(td.path(), &["--study", "export-order", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("[export-order]") && text.contains("0/66"), "{text}");

    let json_val = run_export_order(td.path(), &[]);
    let html_out = slopzero(td.path(), &["--study", "export-order", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    assert_eq!(strip_timings(serde_json::from_str::<Value>(embedded).unwrap()), strip_timings(json_val.clone()));

    let compact_out = slopzero(td.path(), &["--study", "export-order", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact_html = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact_html, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(json_val.clone()));

    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(
        all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "export-order"),
        "expected export-order case inside --study all"
    );

    // 3. 1-vs-4 thread determinism.
    let bin = env!("CARGO_BIN_EXE_slopzero");
    let run_threads = |n: &str| -> Value {
        let out = Command::new(bin)
            .env("RAYON_NUM_THREADS", n)
            .args(["--study", "export-order", "--format", "json"])
            .arg(td.path())
            .output()
            .unwrap();
        assert_eq!(code(&out), 0);
        strip_timings(serde_json::from_slice(&out.stdout).unwrap())
    };
    assert_eq!(run_threads("1"), run_threads("4"));
}

#[test]
fn fallthrough_null_blocking_narrower_conditions_computed_keys_and_method_hooks() {
    // 1. Fall-through vs terminal null blocking: clean exhaustive proof.
    let td_ft = TempDir::new().unwrap();
    write(
        td_ft.path(),
        "package.json",
        r#"{
  "name": "@demo/fallthrough",
  "exports": {
    ".": {
      "node": { "require": "./dist/node.cjs" },
      "default": "./dist/fallback.mjs"
    },
    "./browser-only": {
      "browser": null,
      "default": "./dist/server.mjs"
    }
  }
}
"#,
    );
    let ft_rep = run_export_order(td_ft.path(), &[]);
    assert_eq!(ft_rep["cases"][0]["status"], "exhaustive_within_scope", "{ft_rep}");
    assert_eq!(metric(&ft_rep["cases"][0], "Shadowed branches"), "0/4");

    // 2. Non-types narrower condition (`node`) shadowed by earlier `default`.
    let td_node = TempDir::new().unwrap();
    write(
        td_node.path(),
        "package.json",
        r#"{
  "name": "@demo/shadow-node",
  "exports": {
    ".": {
      "default": "./dist/fallback.mjs",
      "node": "./dist/node.mjs"
    }
  }
}
"#,
    );
    let node_rep = run_export_order(td_node.path(), &[]);
    assert_eq!(node_rep["cases"][0]["status"], "witness", "{node_rep}");
    assert_eq!(metric(&node_rep["cases"][0], "Shadowed branches"), "1/1");

    // 3. Computed dynamic key in generator template emits Unknown for producer while keeping direct witness.
    let dyn_gen = r#"declare function readManifest(): Record<string, any>;
declare const condName: string;
export async function generateExports(_inputs: string[]) {
  const pkg = readManifest();
  pkg.exports = {
    '.': {
      import: { [condName]: './dist/index.d.mts', default: './dist/index.mjs' },
      require: { types: './dist/index.d.cts', default: './dist/index.cjs' },
    },
  };
}
"#;
    let td_dyn = TempDir::new().unwrap();
    write(td_dyn.path(), "scripts/gen.ts", dyn_gen);
    write(td_dyn.path(), "packages/a/package.json", &render_manifest("@demo/a", &["src/index.ts"], false, "dist"));
    write(
        td_dyn.path(),
        "packages/a/tsdown.config.ts",
        r#"import { generateExports } from '../../scripts/gen';
export const input = ['src/index.ts'];
export default {
  entry: input,
  async onSuccess() {
    await generateExports(input);
  },
};
"#,
    );
    let dyn_rep = run_export_order(td_dyn.path(), &[]);
    assert_eq!(dyn_rep["cases"][0]["status"], "witness", "{dyn_rep}");
    assert_eq!(metric(&dyn_rep["cases"][0], "Shadowed branches"), "2/2");
    assert!(dyn_rep["cases"][0]["unknown_reason"].as_str().unwrap_or("").contains("computed property key"), "{dyn_rep}");
}
