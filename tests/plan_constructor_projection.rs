mod support;

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use support::{git, json, slopzero, write};
use tempfile::TempDir;

const PKG_JSON: (&str, &str) = ("package.json", r#"{ "name": "ai-sdk", "private": true, "type": "module", "main": "src/index.ts" }"#);

const NODENEXT_TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
    "module": "nodenext",
    "moduleResolution": "nodenext",
    "target": "es2022"
  }
}"#,
);

const OPENAI_CHAT_TS: &str = r#"export interface OpenAIAdapterConfig {
  apiKey: string;
  baseUrl?: string;
  headers?: Record<string, string>;
}

export class OpenAIAdapter {
  constructor(
    public readonly config: OpenAIAdapterConfig,
    public readonly model: string,
  ) {}

  describe(): string {
    return `${this.model}@${this.config.baseUrl ?? 'default'}`;
  }
}
"#;

// Internal wildcard barrel — forces direct named re-export synthesis with normalized relative path.
const OPENAI_BARREL_TS: &str = r#"export * from './openai/chat.js';
"#;

const GROQ_TS: &str = r#"import { OpenAIAdapter } from './openai.js';

export class GroqProvider {
  constructor(private readonly config: { apiKey: string; baseUrl?: string }) {}

  chat(model: string) {
    return new OpenAIAdapter(
      { apiKey: this.config.apiKey, baseUrl: this.config.baseUrl ?? 'https://api.groq.com/openai/v1' },
      model,
    );
  }
}
"#;

const AZURE_TS: &str = r#"import { OpenAIAdapter } from './openai.js';

export class AzureProvider {
  constructor(private readonly config: { apiKey: string; baseUrl?: string }) {}

  chat(model: string) {
    return new OpenAIAdapter({ apiKey: this.config.apiKey, baseUrl: this.config.baseUrl }, model);
  }
}
"#;

const OLLAMA_TS: &str = r#"import { OpenAIAdapter } from './openai.js';

export class OllamaProvider {
  constructor(private readonly config: { baseUrl?: string }) {}

  chat(model: string) {
    return new OpenAIAdapter(
      { apiKey: 'ollama', baseUrl: this.config.baseUrl ?? 'http://localhost:11434/v1' },
      model,
    );
  }
}
"#;

const XAI_TS: &str = r#"import { OpenAIAdapter } from './openai.js';

export class XaiProvider {
  constructor(private readonly config: { apiKey: string; baseUrl?: string }) {}

  chat(model: string) {
    return new OpenAIAdapter(
      { apiKey: this.config.apiKey, baseUrl: this.config.baseUrl ?? 'https://api.x.ai/v1' },
      model,
    );
  }
}
"#;

const DEEPSEEK_TS: &str = r#"import { OpenAIAdapter } from './openai.js';

export class DeepSeekProvider {
  constructor(private readonly config: { apiKey: string; baseUrl?: string }) {}

  chat(model: string) {
    return new OpenAIAdapter(
      { apiKey: this.config.apiKey, baseUrl: this.config.baseUrl ?? 'https://api.deepseek.com' },
      model,
    );
  }
}
"#;

const MISTRAL_TS: &str = r#"import { OpenAIAdapter } from './openai.js';

export class MistralProvider {
  constructor(private readonly config: { apiKey: string; baseUrl?: string }) {}

  chat(model: string) {
    return new OpenAIAdapter(
      { apiKey: this.config.apiKey, baseUrl: this.config.baseUrl ?? 'https://api.mistral.ai/v1' },
      model,
    );
  }

  embed(input: string): string {
    return `${this.config.apiKey}:${input}`;
  }
}
"#;

// Excluded form 1: conditional spread in object literal.
const OPENROUTER_TS: &str = r#"import { OpenAIAdapter } from './openai.js';

export class OpenRouterProvider {
  constructor(private readonly config: { apiKey: string; baseUrl?: string; headers?: Record<string, string> }) {}

  chat(model: string) {
    return new OpenAIAdapter(
      {
        apiKey: this.config.apiKey,
        baseUrl: this.config.baseUrl ?? 'https://openrouter.ai/api/v1',
        ...(this.config.headers ? { headers: this.config.headers } : {}),
      },
      model,
    );
  }
}
"#;

// Excluded form 2: passing an existing options object directly.
const OPENAI_PROVIDER_TS: &str = r#"import { OpenAIAdapter, type OpenAIAdapterConfig } from './chat.js';

export class OpenAIProvider {
  constructor(private readonly config: OpenAIAdapterConfig) {}

  chat(model: string) {
    return new OpenAIAdapter(this.config, model);
  }
}
"#;

const INDEX_TS: &str = r#"export { OpenAIAdapter } from './providers/openai.js';
export { GroqProvider } from './providers/groq.js';
export { AzureProvider } from './providers/azure.js';
export { OllamaProvider } from './providers/ollama.js';
export { XaiProvider } from './providers/xai.js';
export { DeepSeekProvider } from './providers/deepseek.js';
export { MistralProvider } from './providers/mistral.js';
export { OpenRouterProvider } from './providers/openrouter.js';
export { OpenAIProvider } from './providers/openai/provider.js';
"#;

fn openagent_shape_files() -> Vec<(&'static str, &'static str)> {
    vec![
        PKG_JSON,
        NODENEXT_TSCONFIG,
        ("src/providers/openai/chat.ts", OPENAI_CHAT_TS),
        ("src/providers/openai.ts", OPENAI_BARREL_TS),
        ("src/providers/groq.ts", GROQ_TS),
        ("src/providers/azure.ts", AZURE_TS),
        ("src/providers/ollama.ts", OLLAMA_TS),
        ("src/providers/xai.ts", XAI_TS),
        ("src/providers/deepseek.ts", DEEPSEEK_TS),
        ("src/providers/mistral.ts", MISTRAL_TS),
        ("src/providers/openrouter.ts", OPENROUTER_TS),
        ("src/providers/openai/provider.ts", OPENAI_PROVIDER_TS),
        ("src/index.ts", INDEX_TS),
    ]
}

fn scan(files: &[(&str, &str)], extra_args: &[&str]) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    for (rel, text) in files {
        write(dir.path(), rel, text);
    }
    let mut args = vec!["--fail-on", "none"];
    args.extend_from_slice(extra_args);
    let (code, report) = json(dir.path(), &args);
    assert_eq!(code, 0, "slopzero exited {code}: {report:#}");
    (dir, report)
}

fn rule_findings<'a>(report: &'a Value, rule_id: &str) -> Vec<&'a Value> {
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"].as_str() == Some(rule_id)).collect()
}

fn read_all_files(root: &Path, rels: &[&str]) -> Vec<(String, String)> {
    rels.iter().map(|&r| (r.to_string(), fs::read_to_string(root.join(r)).unwrap())).collect()
}

#[test]
fn six_provider_family_eight_file_verified_refactor_patch_equals_fix_and_idempotent() {
    let files = openagent_shape_files();
    let (_dir, report) = scan(&files, &["--only", "duplicate-constructor-projection"]);

    // 1. Exactly 1 family finding with measure 5 and 5 sibling witnesses.
    let findings = rule_findings(&report, "duplicate-constructor-projection");
    assert_eq!(findings.len(), 1, "expected 1 family finding: {report:#}");
    assert_eq!(findings[0]["measure"].as_u64(), Some(5), "measure must be members - 1 = 5: {findings:#?}");
    assert_eq!(findings[0]["witness"].as_array().unwrap().len(), 5, "expected 5 sibling witnesses: {findings:#?}");

    // 2. Judge-verified 8-file endstate patch with 0 regressions.
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");
    let patch_files: Vec<&str> = report["plan"]["patches"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|p| p["files"].as_array().unwrap().iter())
        .filter_map(|f| f["path"].as_str())
        .collect();
    assert_eq!(patch_files.len(), 8, "expected 8-file verified refactor (6 providers + class + barrel): {patch_files:?}");
    assert!(!patch_files.contains(&"src/providers/openrouter.ts"), "conditional spread must stay excluded");
    assert!(!patch_files.contains(&"src/providers/openai/provider.ts"), "pre-built object must stay excluded");
    assert!(!patch_files.contains(&"src/index.ts"), "public entry point must stay untouched");

    // 3. Apply via `--fix` in dir_fix and via `--patch` + `git apply` in dir_patch, asserting identical bytes.
    let dir_fix = TempDir::new().unwrap();
    let dir_patch = TempDir::new().unwrap();
    git(dir_patch.path(), &["init", "-q"]);
    for (rel, text) in &files {
        write(dir_fix.path(), rel, text);
        write(dir_patch.path(), rel, text);
    }

    let fix_out = slopzero(dir_fix.path(), &["--fix", "--only", "duplicate-constructor-projection", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&fix_out.stderr));

    let patch_file = dir_patch.path().join("slopzero.patch");
    let patch_out = slopzero(
        dir_patch.path(),
        &["--patch", patch_file.to_str().unwrap(), "--only", "duplicate-constructor-projection", "--fail-on", "none"],
    );
    assert_eq!(patch_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&patch_out.stderr));
    let apply = Command::new("git").current_dir(dir_patch.path()).args(["apply", patch_file.to_str().unwrap()]).output().unwrap();
    assert!(apply.status.success(), "git apply failed: {}", String::from_utf8_lossy(&apply.stderr));
    fs::remove_file(&patch_file).unwrap();

    let all_rels: Vec<&str> = files.iter().map(|(r, _)| *r).collect();
    assert_eq!(
        read_all_files(dir_fix.path(), &all_rels),
        read_all_files(dir_patch.path(), &all_rels),
        "`--fix` and `--patch` must produce byte-identical files"
    );

    // 4. Inspect rewritten contents: normalized barrel path, preserved defaults, untouched excluded files.
    let barrel_after = fs::read_to_string(dir_fix.path().join("src/providers/openai.ts")).unwrap();
    assert!(
        barrel_after.contains("export { createOpenAIAdapter } from './openai/chat.js'"),
        "expected direct named re-export with normalized relative path:\n{barrel_after}"
    );
    assert!(!barrel_after.contains("/./"), "barrel path must not contain /./:\n{barrel_after}");

    let chat_after = fs::read_to_string(dir_fix.path().join("src/providers/openai/chat.ts")).unwrap();
    assert!(
        chat_after.contains("export function createOpenAIAdapter(apiKey: string, baseUrl: string | undefined, model: string)"),
        "expected synthesized helper signature:\n{chat_after}"
    );

    let groq_after = fs::read_to_string(dir_fix.path().join("src/providers/groq.ts")).unwrap();
    assert!(
        groq_after.contains("createOpenAIAdapter(this.config.apiKey, this.config.baseUrl ?? 'https://api.groq.com/openai/v1', model)"),
        "Groq default expression must remain at call site:\n{groq_after}"
    );
    let ollama_after = fs::read_to_string(dir_fix.path().join("src/providers/ollama.ts")).unwrap();
    assert!(
        ollama_after.contains("createOpenAIAdapter('ollama', this.config.baseUrl ?? 'http://localhost:11434/v1', model)"),
        "Ollama literal key and default must remain at call site:\n{ollama_after}"
    );
    let mistral_after = fs::read_to_string(dir_fix.path().join("src/providers/mistral.ts")).unwrap();
    assert!(mistral_after.contains("embed(input: string): string"), "Mistral second method must stay intact:\n{mistral_after}");

    assert_eq!(fs::read_to_string(dir_fix.path().join("src/providers/openrouter.ts")).unwrap(), OPENROUTER_TS);
    assert_eq!(fs::read_to_string(dir_fix.path().join("src/providers/openai/provider.ts")).unwrap(), OPENAI_PROVIDER_TS);
    assert_eq!(fs::read_to_string(dir_fix.path().join("src/index.ts")).unwrap(), INDEX_TS);

    // 5. Idempotent second pass: 0 findings and 0 patch edits.
    let (post_code, post_report) = json(dir_fix.path(), &["--only", "duplicate-constructor-projection", "--fail-on", "none"]);
    assert_eq!(post_code, 0);
    assert_eq!(rule_findings(&post_report, "duplicate-constructor-projection").len(), 0, "{post_report:#}");
    assert!(post_report["plan"]["patches"].as_array().unwrap().is_empty(), "second pass must emit 0 edits: {post_report:#}");
}

#[test]
fn renamed_and_moved_variant_produces_identical_verdict_and_verified_patch() {
    let renamed: Vec<(String, String)> = openagent_shape_files()
        .into_iter()
        .map(|(path, content)| {
            let new_path = path
                .replace("providers/openai/chat.ts", "connectors/gateway/transport.ts")
                .replace("providers/openai/provider.ts", "connectors/gateway/direct.ts")
                .replace("providers/openai.ts", "connectors/gateway.ts")
                .replace("providers/", "connectors/");
            let new_content = content
                .replace("OpenAIAdapterConfig", "GatewayClientOptions")
                .replace("OpenAIAdapter", "GatewayClient")
                .replace("apiKey", "token")
                .replace("baseUrl", "endpoint")
                .replace("./openai/chat.js", "./gateway/transport.js")
                .replace("./openai.js", "./gateway.js")
                .replace("./chat.js", "./transport.js")
                .replace("./providers/openai/provider.js", "./connectors/gateway/direct.js")
                .replace("./providers/openai.js", "./connectors/gateway.js")
                .replace("./providers/", "./connectors/");
            (new_path, new_content)
        })
        .collect();
    let borrowed: Vec<(&str, &str)> = renamed.iter().map(|(p, c)| (p.as_str(), c.as_str())).collect();

    let (dir, report) = scan(&borrowed, &["--only", "duplicate-constructor-projection"]);
    let findings = rule_findings(&report, "duplicate-constructor-projection");
    assert_eq!(findings.len(), 1, "renamed variant must produce 1 family finding: {report:#}");
    assert_eq!(findings[0]["measure"].as_u64(), Some(5));
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");

    let fix_out = slopzero(dir.path(), &["--fix", "--only", "duplicate-constructor-projection", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0));
    let transport_after = fs::read_to_string(dir.path().join("src/connectors/gateway/transport.ts")).unwrap();
    assert!(
        transport_after.contains("export function createGatewayClient(token: string, endpoint: string | undefined, model: string)"),
        "expected renamed helper:\n{transport_after}"
    );
    let (_, post_report) = json(dir.path(), &["--only", "duplicate-constructor-projection", "--fail-on", "none"]);
    assert_eq!(rule_findings(&post_report, "duplicate-constructor-projection").len(), 0);
}

#[test]
fn negative_control_fewer_than_three_files() {
    let files = [
        PKG_JSON,
        NODENEXT_TSCONFIG,
        ("src/providers/openai/chat.ts", OPENAI_CHAT_TS),
        ("src/providers/openai.ts", OPENAI_BARREL_TS),
        ("src/providers/groq.ts", GROQ_TS),
        ("src/providers/azure.ts", AZURE_TS),
        (
            "src/index.ts",
            "export { OpenAIAdapter } from './providers/openai.js';\nexport { GroqProvider } from './providers/groq.js';\nexport { AzureProvider } from './providers/azure.js';\n",
        ),
    ];
    let (_dir, report) = scan(&files, &["--only", "duplicate-constructor-projection"]);
    assert_eq!(rule_findings(&report, "duplicate-constructor-projection").len(), 0, "{report:#}");
}

#[test]
fn negative_control_conditional_spread_and_prebuilt_object() {
    let spread_a = OPENROUTER_TS.replace("OpenRouterProvider", "SpreadA");
    let spread_b = OPENROUTER_TS.replace("OpenRouterProvider", "SpreadB");
    let spread_c = OPENROUTER_TS.replace("OpenRouterProvider", "SpreadC");
    let pre_a = OPENAI_PROVIDER_TS.replace("OpenAIProvider", "PreA").replace("./chat.js", "./openai.js");
    let pre_b = OPENAI_PROVIDER_TS.replace("OpenAIProvider", "PreB").replace("./chat.js", "./openai.js");
    let pre_c = OPENAI_PROVIDER_TS.replace("OpenAIProvider", "PreC").replace("./chat.js", "./openai.js");
    let files = [
        PKG_JSON,
        NODENEXT_TSCONFIG,
        ("src/providers/openai/chat.ts", OPENAI_CHAT_TS),
        ("src/providers/openai.ts", OPENAI_BARREL_TS),
        ("src/providers/sa.ts", spread_a.as_str()),
        ("src/providers/sb.ts", spread_b.as_str()),
        ("src/providers/sc.ts", spread_c.as_str()),
        ("src/providers/pa.ts", pre_a.as_str()),
        ("src/providers/pb.ts", pre_b.as_str()),
        ("src/providers/pc.ts", pre_c.as_str()),
        (
            "src/index.ts",
            "export { SpreadA } from './providers/sa.js';\nexport { SpreadB } from './providers/sb.js';\nexport { SpreadC } from './providers/sc.js';\nexport { PreA } from './providers/pa.js';\nexport { PreB } from './providers/pb.js';\nexport { PreC } from './providers/pc.js';\n",
        ),
    ];
    let (_dir, report) = scan(&files, &["--only", "duplicate-constructor-projection"]);
    assert_eq!(rule_findings(&report, "duplicate-constructor-projection").len(), 0, "{report:#}");
}

#[test]
fn negative_control_ambiguous_star_reexport() {
    let files = [
        PKG_JSON,
        NODENEXT_TSCONFIG,
        ("src/providers/openai/chat_a.ts", OPENAI_CHAT_TS),
        ("src/providers/openai/chat_b.ts", OPENAI_CHAT_TS),
        ("src/providers/openai.ts", "export * from './openai/chat_a.js';\nexport * from './openai/chat_b.js';\n"),
        ("src/providers/groq.ts", GROQ_TS),
        ("src/providers/azure.ts", AZURE_TS),
        ("src/providers/ollama.ts", OLLAMA_TS),
        (
            "src/index.ts",
            "export { GroqProvider } from './providers/groq.js';\nexport { AzureProvider } from './providers/azure.js';\nexport { OllamaProvider } from './providers/ollama.js';\n",
        ),
    ];
    let (_dir, report) = scan(&files, &["--only", "duplicate-constructor-projection"]);
    assert_eq!(rule_findings(&report, "duplicate-constructor-projection").len(), 0, "{report:#}");
}

#[test]
fn negative_control_observable_namespace_enumeration() {
    let files = [
        PKG_JSON,
        NODENEXT_TSCONFIG,
        ("src/providers/openai/chat.ts", OPENAI_CHAT_TS),
        ("src/providers/openai.ts", OPENAI_BARREL_TS),
        ("src/providers/groq.ts", GROQ_TS),
        ("src/providers/azure.ts", AZURE_TS),
        ("src/providers/ollama.ts", OLLAMA_TS),
        (
            "src/providers/inspect.ts",
            "import * as openaiNs from './openai.js';\nexport function exportedNames(): string[] { return Object.keys(openaiNs); }\n",
        ),
        (
            "src/index.ts",
            "export { GroqProvider } from './providers/groq.js';\nexport { AzureProvider } from './providers/azure.js';\nexport { OllamaProvider } from './providers/ollama.js';\nexport { exportedNames } from './providers/inspect.js';\n",
        ),
    ];
    let (_dir, report) = scan(&files, &["--only", "duplicate-constructor-projection"]);
    assert_eq!(rule_findings(&report, "duplicate-constructor-projection").len(), 0, "{report:#}");
}

#[test]
fn caller_still_referencing_class_type_keeps_class_import_cleanly() {
    let groq_with_ret_type = r#"import { OpenAIAdapter } from './openai.js';

export class GroqProvider {
  constructor(private readonly config: { apiKey: string; baseUrl?: string }) {}

  chat(model: string): OpenAIAdapter {
    return new OpenAIAdapter(
      { apiKey: this.config.apiKey, baseUrl: this.config.baseUrl ?? 'https://api.groq.com/openai/v1' },
      model,
    );
  }
}
"#;
    let files = [
        PKG_JSON,
        NODENEXT_TSCONFIG,
        ("src/providers/openai/chat.ts", OPENAI_CHAT_TS),
        ("src/providers/openai.ts", "export { OpenAIAdapter } from './openai/chat.js';\n"),
        ("src/providers/groq.ts", groq_with_ret_type),
        ("src/providers/azure.ts", AZURE_TS),
        ("src/providers/ollama.ts", OLLAMA_TS),
        (
            "src/index.ts",
            "export { OpenAIAdapter } from './providers/openai.js';\nexport { GroqProvider } from './providers/groq.js';\nexport { AzureProvider } from './providers/azure.js';\nexport { OllamaProvider } from './providers/ollama.js';\n",
        ),
    ];
    let (dir, report) = scan(&files, &["--only", "duplicate-constructor-projection"]);
    assert_eq!(report["plan"]["endstate"]["findings_cured"].as_u64(), Some(1), "{report:#}");
    assert_eq!(report["plan"]["endstate"]["zero_regressions"].as_bool(), Some(true), "{report:#}");

    let fix_out = slopzero(dir.path(), &["--fix", "--only", "duplicate-constructor-projection", "--fail-on", "none"]);
    assert_eq!(fix_out.status.code(), Some(0));
    let groq_after = fs::read_to_string(dir.path().join("src/providers/groq.ts")).unwrap();
    assert!(
        groq_after.contains("import { OpenAIAdapter, createOpenAIAdapter } from './openai.js';"),
        "must preserve OpenAIAdapter import when still referenced as return type:\n{groq_after}"
    );
    let azure_after = fs::read_to_string(dir.path().join("src/providers/azure.ts")).unwrap();
    assert!(
        azure_after.contains("import { createOpenAIAdapter } from './openai.js';"),
        "must prune unused OpenAIAdapter import when no other references remain:\n{azure_after}"
    );
}
