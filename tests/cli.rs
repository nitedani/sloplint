//! The command-line contract the PR gate depends on: exit codes, fail-closed input checks,
//! deterministic output, and diff mode reporting only what a change adds.

mod support;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use support::{code, commit, git, json, repo, rules, slopzero, write};
use tempfile::TempDir;

const LOST_ERROR: &str = "export function load(read: () => string) {\n  try {\n    return read()\n  } finally {\n    return null\n  }\n}\n";
const CLEAN: &str = "export function add(a: number, b: number) {\n  return a + b\n}\n";

#[test]
fn exit_codes_follow_fail_on() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/ok.ts", CLEAN);
    assert_eq!(code(&slopzero(td.path(), &[])), 0);
    write(td.path(), "src/load.ts", LOST_ERROR);
    assert_eq!(code(&slopzero(td.path(), &[])), 1);
    assert_eq!(code(&slopzero(td.path(), &["--fail-on", "none"])), 0);
    write(td.path(), ".slopzero.toml", "[rules]\n\"finally-overrides-error\" = \"p3\"\n");
    assert_eq!(code(&slopzero(td.path(), &[])), 0);
    assert_eq!(code(&slopzero(td.path(), &["--fail-on", "p2"])), 0);
    assert_eq!(code(&slopzero(td.path(), &["--fail-on", "p3"])), 1);
    assert_eq!(code(&slopzero(td.path(), &["--fail-on", "warn"])), 1, "the old name of p4");
    assert_eq!(code(&slopzero(td.path(), &["--strict"])), 1);
    write(td.path(), ".slopzero.toml", "fail_on = \"p3\"\n[rules]\n\"finally-overrides-error\" = \"p3\"\n");
    assert_eq!(code(&slopzero(td.path(), &[])), 1);
    assert_eq!(code(&slopzero(td.path(), &["--fail-on", "error"])), 0, "the old name of p1");
    write(td.path(), ".slopzero.toml", "fail_on = \"error\"\n[rules]\n\"finally-overrides-error\" = \"p3\"\n");
    assert_eq!(code(&slopzero(td.path(), &[])), 0, "config accepts error alias for p1");
    write(td.path(), ".slopzero.toml", "fail_on = \"warn\"\n[rules]\n\"finally-overrides-error\" = \"p3\"\n");
    assert_eq!(code(&slopzero(td.path(), &[])), 1, "config accepts warn alias for p4");
    write(td.path(), ".slopzero.toml", "strict = true\n[rules]\n\"finally-overrides-error\" = \"p3\"\n");
    assert_eq!(code(&slopzero(td.path(), &[])), 1);
}

#[test]
fn limits_come_from_the_config_and_strict() {
    let note = "// Timestamps are UTC.\n// Levels are lowercase.\nfunction level(line: string) {\n  return line\n}\nexport const levels = [level]\n";
    let td = TempDir::new().unwrap();
    write(td.path(), "src/log.ts", note);
    assert!(rules(&json(td.path(), &[]).1).is_empty());
    assert_eq!(rules(&json(td.path(), &["--strict"]).1), ["long-comment"]);
    write(td.path(), ".slopzero.toml", "[rules]\n\"long-comment\" = { max = 1 }\n");
    assert_eq!(rules(&json(td.path(), &[]).1), ["long-comment"]);
    write(td.path(), ".slopzero.toml", "[rules]\n\"unused-file\" = { max = 1 }\n");
    assert_eq!(code(&slopzero(td.path(), &[])), 2);
}

#[test]
fn a_repo_without_typescript_passes() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/main.rs", "fn main() {}\n");
    write(td.path(), "README.md", "# x\n\nA robust and seamless tool.\n");
    write(td.path(), "CHANGELOG.md", "# 1.0\n\nFixed a leak.:contentReference[oaicite:0]{index=0}\n");
    let (status, report) = json(td.path(), &[]);
    assert_eq!((status, rules(&report)), (0, vec!["ai-prose-comment".to_string()]), "{report}");
    assert_eq!((report["files"]["analyzed"].as_u64(), report["files"]["unparsed"].as_u64()), (Some(1), Some(0)));
    write(td.path(), "README.md", "# x\n\nA tool.:contentReference[oaicite:0]{index=0}\n");
    assert_eq!(code(&slopzero(td.path(), &[])), 1);
}

#[test]
fn invalid_input_exits_2() {
    let td = repo(&[("src/a.ts", CLEAN)]);
    let dir = td.path();
    for args in [
        &["--only", "no-such-rule"][..],
        &["--ignore", "no-such-rule"],
        &["--ignore", "parse-error"],
        &["--allow", "missing.allow"],
        &["--allow", ".slopzero.allow", "--diff", "main"],
        &["--diff", "no-such-rev"],
        &["--diff", "main..no-such-rev"],
        &["--lang", "ts"],
        &["--lane", "local"],
        &["--summary"],
        &["--top", "5"],
        &["--sort", "path"],
        &["--budget", "abc"],
        &["--budget", "-5s"],
        &["--update-allow", "x.allow", "--diff", "main"],
        &["--format", "xml"],
        &["no-such-dir"],
    ] {
        assert_eq!(code(&slopzero(dir, args)), 2, "{args:?}");
    }
    for config in [
        "typo = true\n",
        "[rules]\n\"no-such-rule\" = \"p1\"\n",
        "[rules]\n\"finally-overrides-error\" = \"fatal\"\n",
        "[rules]\n\"finally-overrides-error\" = \"error\"\n",
        "budget = \"abc\"\n",
        "[rules]\n\"parse-error\" = \"off\"\n",
        "exclude = [\"[\"]\n",
        "[policy]\nno_console_log = true\n",
        "[[package]]\npath = \"packages/a\"\nprofile = \"service\"\n",
    ] {
        write(dir, ".slopzero.toml", config);
        assert_eq!(code(&slopzero(dir, &[])), 2, "{config}");
    }
    let plain = TempDir::new().unwrap();
    assert_eq!(code(&slopzero(plain.path(), &["--diff", "main"])), 2);
}

#[test]
fn a_config_or_allowlist_that_is_not_utf8_exits_2() {
    // What Windows PowerShell's `>` writes: UTF-16LE with a byte-order mark.
    let utf16 = |text: &str| -> Vec<u8> { [0xFF, 0xFE].into_iter().chain(text.encode_utf16().flat_map(u16::to_le_bytes)).collect() };
    for file in [".slopzero.toml", ".slopzero.allow"] {
        let td = TempDir::new().unwrap();
        write(td.path(), "src/a.ts", CLEAN);
        fs::write(td.path().join(file), utf16("strict = true\n")).unwrap();
        let out = slopzero(td.path(), &[]);
        assert_eq!(code(&out), 2, "{file}: {}", String::from_utf8_lossy(&out.stdout));
        assert!(String::from_utf8_lossy(&out.stderr).contains(&format!("invalid {file}: not UTF-8")));
    }
}

#[test]
fn a_change_that_breaks_the_config_exits_2() {
    let td = repo(&[("src/a.ts", CLEAN), (".slopzero.toml", "[rules]\n\"type-assertion\" = \"off\"\n")]);
    write(td.path(), ".slopzero.toml", "[rules]\n\"type-asertion\" = \"off\"\n");
    commit(td.path(), "typo");
    for diff in ["main..feature", "main"] {
        let out = slopzero(td.path(), &["--diff", diff]);
        assert_eq!(code(&out), 2, "{diff}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("`type-asertion` is not a slopzero rule"));
    }
}

#[test]
fn a_clean_worktree_holds_what_head_holds() {
    let td = repo(&[
        ("package.json", "{\"name\":\"app\",\"private\":true,\"main\":\"src/main.ts\"}\n"),
        (".gitignore", "src/gen/\n"),
        ("src/main.ts", "import { api } from './gen/api.js'\nexport function main() {\n  return api\n}\n"),
    ]);
    let dir = td.path();
    write(dir, "src/gen/api.ts", "export const api = 1\n");
    git(dir, &["add", "-f", "src/gen/api.ts"]);
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("main.ts", dir.join("src/link.ts")).unwrap();
        git(dir, &["add", "src/link.ts"]);
    }
    let vendor = dir.join("vendor");
    write(&vendor, "vendor.ts", LOST_ERROR);
    git(&vendor, &["init", "-q"]);
    git(&vendor, &["add", "vendor.ts"]);
    git(&vendor, &["-c", "user.name=t", "-c", "user.email=t@example.com", "commit", "-q", "-m", "vendor"]);
    git(dir, &["add", "vendor"]);
    git(dir, &["commit", "-q", "-m", "generated code, a symlink and a submodule"]);
    for args in [&["--diff", "HEAD"][..], &[]] {
        let (status, report) = json(dir, args);
        assert_eq!((status, rules(&report)), (0, vec![]), "{args:?}: {report}");
    }
}

#[cfg(unix)]
#[test]
fn a_file_name_that_is_not_utf8_is_skipped_and_the_rest_linted() {
    use std::os::unix::ffi::OsStrExt;
    let td = repo(&[("src/ok.ts", CLEAN)]);
    let dir = td.path();
    write(dir, "src/load.ts", LOST_ERROR);
    fs::write(dir.join("src").join(std::ffi::OsStr::from_bytes(b"lat\xe9.ts")), "export const l = 1\n").unwrap();
    let (status, report) = json(dir, &[]);
    assert_eq!(status, 1, "{report}");
    assert!(rules(&report).contains(&"finally-overrides-error".to_string()), "{report}");
    commit(dir, "a Latin-1 file name");
    let (status, report) = json(dir, &["--diff", "main..feature"]);
    assert_eq!(status, 1, "{report}");
    assert!(rules(&report).contains(&"finally-overrides-error".to_string()), "{report}");
}

#[test]
fn type_aware_rules_read_the_types_of_installed_packages() {
    let td = TempDir::new().unwrap();
    let main = "import { save } from 'store'\nexport function main() {\n  save()\n}\n";
    write(td.path(), "src/main.ts", main);
    assert_eq!(rules(&json(td.path(), &[]).1), Vec::<String>::new());
    write(td.path(), "node_modules/store/package.json", "{\"name\":\"store\",\"types\":\"index.d.ts\"}\n");
    write(td.path(), "node_modules/store/index.d.ts", "export declare function save(): Promise<void>;\n");
    let (_, report) = json(td.path(), &[]);
    assert_eq!(rules(&report), ["floating-promise"]);
    assert_eq!(report["findings"][0]["span"]["line"], 3);
}

#[test]
fn the_summary_says_whether_the_packages_the_code_calls_were_summarized() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/main.ts", "import { save } from 'store'\nexport function main() {\n  return save()\n}\n");
    let libraries = |dir: &Path| {
        let out = slopzero(dir, &["--format", "text"]);
        String::from_utf8(out.stdout).unwrap().lines().find(|l| l.starts_with("libraries: ")).map(str::to_string)
    };
    assert_eq!(libraries(td.path()).as_deref(), Some("libraries: not installed, 0 summarized"));
    write(td.path(), "node_modules/store/package.json", "{\"name\":\"store\",\"type\":\"module\",\"main\":\"index.js\"}\n");
    write(td.path(), "node_modules/store/index.js", "export function save() {\n  return 1\n}\n");
    assert_eq!(libraries(td.path()).as_deref(), Some("libraries: 1 of 1 packages summarized (1 of 1 exports, 1 files read)"));
    write(td.path(), "src/main.ts", CLEAN);
    assert_eq!(libraries(td.path()), None);
}

#[test]
fn each_snapshot_is_type_checked_as_committed() {
    let caller = "import { save } from './api'\nexport function run() {\n  save()\n}\n";
    let td = repo(&[("src/api.ts", "export function save(): void {}\n"), ("src/run.ts", caller)]);
    let dir = td.path();
    assert_eq!(rules(&json(dir, &[]).1), Vec::<String>::new());
    write(dir, "src/api.ts", "export async function save(): Promise<void> {}\n");
    commit(dir, "make save async");
    for spec in ["main", "main..feature", "main...feature"] {
        let (_, report) = json(dir, &["--diff", spec]);
        assert_eq!(rules(&report), ["absent-consumer-break", "sync-to-async", "floating-promise"], "shape first: {spec}: {report}");
        assert_eq!((&report["findings"][2]["path"], &report["findings"][2]["status"]), (&"src/run.ts".into(), &"new".into()));
    }
    assert_eq!(rules(&json(dir, &["--diff", "feature..main"]).1), Vec::<String>::new());
}

#[test]
fn output_is_byte_identical_across_runs() {
    let td = TempDir::new().unwrap();
    for i in 0..30 {
        write(td.path(), &format!("src/m{i}/index.ts"), LOST_ERROR);
        write(td.path(), &format!("src/m{i}/c.tsx"), "export const C = (x: any) => (x.then ? 1 : 2)\n");
    }
    let first_text = slopzero(td.path(), &["--format", "text", "--budget", "none"]).stdout;
    assert!(!first_text.is_empty());
    for _ in 0..5 {
        assert_eq!(slopzero(td.path(), &["--format", "text", "--budget", "none"]).stdout, first_text, "text output changed between runs");
    }
    let strip = |mut v: serde_json::Value| {
        for ptr in ["/plan/budget", "/runs/0/properties/plan/budget"] {
            if let Some(b) = v.pointer_mut(ptr) {
                b["analysis_ms"] = serde_json::json!(0);
                b["planning_ms"] = serde_json::json!(0);
            }
        }
        v
    };
    for format in ["json", "sarif"] {
        let parse = || strip(serde_json::from_slice(&slopzero(td.path(), &["--format", format, "--budget", "none"]).stdout).unwrap());
        let first = parse();
        for _ in 0..5 {
            assert_eq!(parse(), first, "{format} output changed between runs");
        }
    }
}

#[test]
fn diff_reports_only_what_the_change_adds() {
    let td = repo(&[("src/existing.ts", LOST_ERROR), ("src/clean.ts", CLEAN)]);
    let dir = td.path();
    write(dir, "src/clean.ts", &CLEAN.replace("a + b", "b + a"));
    let (status, report) = json(dir, &["--diff", "main"]);
    assert_eq!(status, 0, "{report}");
    assert_eq!(report["inherited"], 1);

    write(dir, "src/clean.ts", &format!("{CLEAN}{}", LOST_ERROR.replace("load", "load2")));
    let (status, report) = json(dir, &["--diff", "main"]);
    assert_eq!(status, 1);
    assert_eq!(rules(&report), ["finally-overrides-error"]);
    assert_eq!(report["findings"][0]["path"], "src/clean.ts");
    assert_eq!(report["findings"][0]["status"], "new");

    commit(dir, "add slop");
    for spec in ["main..feature", "main...feature", "main..HEAD"] {
        let (status, report) = json(dir, &["--diff", spec]);
        assert_eq!((status, rules(&report)), (1, vec!["finally-overrides-error".to_string()]), "{spec}");
    }
    assert_eq!(code(&slopzero(dir, &["--diff", "feature..main"])), 0);
}

#[test]
fn keys_ignore_line_shifts_and_local_names() {
    let fallback = "export function load(read: () => string) {\n  try {\n    return read()\n  } catch {\n    const fallback = ''\n    return fallback\n  }\n}\n";
    let td = TempDir::new().unwrap();
    write(td.path(), "src/load.ts", fallback);
    let key = |dir: &Path| json(dir, &[]).1["findings"][0]["key"].as_str().unwrap().to_string();
    let before = key(td.path());
    write(td.path(), "src/load.ts", &format!("// header\n\n{}", fallback.replace("fallback", "empty")));
    assert_eq!(key(td.path()), before);
    write(td.path(), "src/load.ts", &fallback.replace("''", "'?'"));
    assert_ne!(key(td.path()), before, "a different subject must get a different key");
}

#[test]
fn moving_and_renaming_slop_adds_nothing() {
    let td = repo(&[("src/existing.ts", LOST_ERROR)]);
    let dir = td.path();
    fs::create_dir_all(dir.join("src/moved")).unwrap();
    git(dir, &["mv", "src/existing.ts", "src/moved/old.ts"]);
    write(dir, "src/moved/old.ts", &format!("\n{}", LOST_ERROR.replace("load", "loadText")));
    commit(dir, "move the file and rename the function");
    let (status, report) = json(dir, &["--diff", "main..feature"]);
    assert_eq!(status, 0, "{report}");
    assert_eq!(report["inherited"], 1);
}

#[test]
fn surface_growth_weighs_what_one_change_adds_to_existing_api() {
    let exports = |names: &[&str]| names.iter().map(|n| format!("export const {n} = '{n}'\n")).collect::<String>();
    let options = |members: &[&str]| {
        format!("export interface Options {{\n{}}}\n", members.iter().map(|m| format!("  {m}: string\n")).collect::<String>())
    };
    let td = repo(&[("package.json", APP), ("src/index.ts", &format!("{}{}", options(&["url"]), exports(&["a"])))]);
    let dir = td.path();
    let surface = |dir: &Path| {
        let report = json(dir, &["--diff", "main"]).1;
        let messages = report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "surface-growth");
        messages.map(|f| f["message"].as_str().unwrap().to_string()).collect::<Vec<_>>()
    };

    write(
        dir,
        "src/index.ts",
        &format!("{}{}", options(&["url", "method", "headers", "body"]), exports(&["a", "b", "c", "d", "e", "f", "g", "h"])),
    );
    write(dir, "src/fresh.ts", &exports(&["i", "j", "k", "l", "m", "n", "o", "p", "q"]));
    assert_eq!(surface(dir), Vec::<String>::new(), "three new members, seven new exports and a new file are not growth");

    write(
        dir,
        "src/index.ts",
        &format!(
            "{}{}",
            options(&["url", "method", "headers", "body", "retries"]),
            exports(&["a", "b", "c", "d", "e", "f", "g", "h", "i"])
        ),
    );
    assert_eq!(
        surface(dir),
        [
            "this file gains 8 exports in this change: b, c, d, e, f, g, h, i",
            "`Options` gains 4 members in this change: method, headers, body, retries",
        ]
    );
}

const APP: &str = "{ \"name\": \"app\", \"private\": true, \"main\": \"src/index.ts\" }\n";

#[test]
fn removing_the_last_importer_reports_the_export_with_its_base_importer() {
    let index = "import { kept, dropped } from './lib'\n\nconsole.info(kept(), dropped())\n";
    let lib = "export const kept = () => 1\nexport const dropped = () => 2\n";
    let td = repo(&[("package.json", APP), ("src/index.ts", index), ("src/lib.ts", lib)]);
    let dir = td.path();
    write(dir, "src/index.ts", "import { kept } from './lib'\n\nconsole.info(kept())\n");
    let (status, report) = json(dir, &["--diff", "main", "--fail-on", "p2"]);
    assert_eq!((status, rules(&report)), (1, vec!["unused-export".to_string()]), "{report}");
    let finding = &report["findings"][0];
    assert_eq!((finding["path"].as_str(), finding["span"]["line"].as_u64()), (Some("src/lib.ts"), Some(2)));
    let witness = &finding["witness"][0];
    assert_eq!(witness["path"], "src/index.ts");
    assert_eq!(witness["note"], "imported `dropped` here at base");
}

#[test]
fn an_import_that_closes_a_cycle_is_reported_with_that_import() {
    let td = repo(&[
        ("package.json", APP),
        ("src/index.ts", "import { a } from './a'\n\na()\n"),
        ("src/a.ts", "import { b } from './b'\n\nexport const a = () => b()\n"),
        ("src/b.ts", "export const b = () => 1\n"),
    ]);
    let dir = td.path();
    write(dir, "src/b.ts", "import { a } from './a'\n\nexport const b = () => a\n");
    let (status, report) = json(dir, &["--diff", "main", "--fail-on", "p2"]);
    assert_eq!((status, rules(&report)), (1, vec!["module-cycle".to_string()]), "{report}");
    let witness = report["findings"][0]["witness"].as_array().unwrap();
    assert_eq!(witness[0]["path"], "src/b.ts");
    assert!(witness[0]["note"].as_str().unwrap().starts_with("new import, closing this cycle"), "{witness:?}");
    assert_eq!(witness.len(), 2);
}

#[test]
fn a_second_copy_of_existing_slop_is_new() {
    let td = repo(&[("src/a.ts", LOST_ERROR)]);
    write(td.path(), "src/b.ts", LOST_ERROR);
    let (status, report) = json(td.path(), &["--diff", "main"]);
    assert_eq!(status, 1);
    assert_eq!(report["findings"][0]["path"], "src/b.ts");
}

#[test]
fn a_subdirectory_scan_maps_diff_paths() {
    let td = repo(&[("packages/app/src/ok.ts", CLEAN), ("packages/lib/src/ok.ts", CLEAN)]);
    write(td.path(), "packages/app/src/load.ts", LOST_ERROR);
    write(td.path(), "packages/lib/src/load.ts", LOST_ERROR);
    let (status, report) = json(&td.path().join("packages/app"), &["--diff", "main"]);
    assert_eq!(status, 1);
    let paths: Vec<&str> = report["findings"].as_array().unwrap().iter().map(|f| f["path"].as_str().unwrap()).collect();
    assert_eq!(paths, ["packages/app/src/load.ts"]);
    let (status, _) = json(td.path(), &["packages/lib", "--diff", "main"]);
    assert_eq!(status, 1);
}

#[test]
fn policy_comes_from_the_base_in_diff_mode() {
    let td = repo(&[("src/ok.ts", CLEAN)]);
    write(td.path(), ".slopzero.toml", "exclude = [\"src/**\"]\n[rules]\n\"finally-overrides-error\" = \"off\"\n");
    write(td.path(), ".slopzero.allow", "");
    write(td.path(), "src/load.ts", LOST_ERROR);
    let out = slopzero(td.path(), &["--diff", "main"]);
    assert_eq!(code(&out), 1);
    assert!(String::from_utf8_lossy(&out.stdout).contains("the base's copy applies until it merges"));
    assert_eq!(code(&slopzero(td.path(), &[])), 0, "a full scan reads the worktree's policy");
}

#[test]
fn marking_a_hand_written_file_generated_is_reported() {
    let td = repo(&[("src/load.ts", LOST_ERROR)]);
    write(td.path(), "src/load.ts", &format!("// @generated\n{LOST_ERROR}"));
    let (status, report) = json(td.path(), &["--diff", "main"]);
    assert_eq!(status, 1);
    assert_eq!(rules(&report), ["generated-marker-added"]);
    write(td.path(), "src/new.ts", &format!("// Code generated by protoc. DO NOT EDIT.\n{LOST_ERROR}"));
    write(td.path(), "src/load.ts", LOST_ERROR);
    assert_eq!(code(&slopzero(td.path(), &["--diff", "main"])), 0, "a new generated file is not a marker added");
}

#[test]
fn the_allowlist_mutes_current_findings_but_not_parse_errors() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/load.ts", LOST_ERROR);
    write(td.path(), "src/broken.ts", "export const x = 1 +;\n");
    let out = slopzero(td.path(), &["--update-allow", ".slopzero.allow"]);
    assert_eq!(code(&out), 0);
    let allow = fs::read_to_string(td.path().join(".slopzero.allow")).unwrap();
    assert!(allow.contains("finally-overrides-error:src/load.ts#load:"), "{allow}");
    let (status, report) = json(td.path(), &[]);
    assert_eq!((status, rules(&report)), (1, vec!["parse-error".to_string()]));
    write(td.path(), "src/broken.ts", "export const x = 1\n");
    assert_eq!(code(&slopzero(td.path(), &[])), 0);
    write(td.path(), "custom.allow", "");
    assert_eq!(code(&slopzero(td.path(), &["--allow", "custom.allow"])), 1);
}

#[test]
fn generated_files_are_counted_and_large_sources_are_linted() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/api.ts", &format!("/* auto-generated by OpenAPI Generator */\n{LOST_ERROR}"));
    write(td.path(), ".gitattributes", "src/proto/** linguist-generated\n");
    write(td.path(), "src/proto/msg.ts", LOST_ERROR);
    write(td.path(), "client/.openapi-generator/FILES", "apis/PetApi.ts\n");
    write(td.path(), "client/apis/PetApi.ts", &format!("{LOST_ERROR}import './gone'\n"));
    let (status, report) = json(td.path(), &["--strict"]);
    assert_eq!(status, 0, "{report}");
    assert_eq!(report["files"]["generated"], 3);
    for bytes in [(1 << 20) - 1, 1 << 20, (1 << 20) + 1, 2 << 20] {
        let padding = " ".repeat(bytes - LOST_ERROR.len());
        write(td.path(), "src/big.ts", &format!("{padding}{LOST_ERROR}"));
        let (status, report) = json(td.path(), &["--strict", "--only", "finally-overrides-error"]);
        assert_eq!(status, 1, "{report}");
        assert_eq!(rules(&report), ["finally-overrides-error"], "{bytes}");
        assert_eq!(report["findings"][0]["path"], "src/big.ts");
        assert_eq!(report["files"]["generated"], 3);
        assert!(report["files"]["skipped"].as_array().unwrap().is_empty());
    }
}

#[test]
fn a_manifest_that_does_not_parse_is_reported() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", "{ \"name\": ");
    write(td.path(), "src/ok.ts", CLEAN);
    let (status, report) = json(td.path(), &[]);
    assert_eq!((status, rules(&report)), (1, vec!["parse-error".to_string()]));
    assert_eq!(report["findings"][0]["path"], "package.json");
}

#[test]
fn sarif_carries_rules_and_fingerprints() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/load.ts", LOST_ERROR);
    let out = slopzero(td.path(), &["--format", "sarif"]);
    assert_eq!(code(&out), 1);
    let sarif: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let run = &sarif["runs"][0];
    assert_eq!(sarif["version"], "2.1.0");
    let ids: Vec<&str> = run["tool"]["driver"]["rules"].as_array().unwrap().iter().map(|r| r["id"].as_str().unwrap()).collect();
    assert!(ids.contains(&"finally-overrides-error") && ids.contains(&"parse-error"));
    let result = &run["results"][0];
    assert_eq!(ids[result["ruleIndex"].as_u64().unwrap() as usize], "finally-overrides-error");
    assert_eq!(
        (result["level"].as_str(), result["rank"].as_f64(), result["properties"]["priority"].as_str()),
        (Some("error"), Some(100.0), Some("P1"))
    );
    assert!(result["partialFingerprints"]["slopzero/v1"].as_str().unwrap().starts_with("finally-overrides-error:src/load.ts#load:"));
    assert_eq!(result["locations"][0]["physicalLocation"]["artifactLocation"]["uriBaseId"], "%SRCROOT%");
}

#[test]
fn findings_sort_canonically_by_priority_and_impact() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/a.ts", "export const pick = (a: boolean, b: boolean) => (a ? (b ? 1 : 2) : 3)\n");
    write(td.path(), "src/b.ts", "async function save() {}\nexport function run() {\n  save()\n}\n");
    write(td.path(), "src/c.ts", LOST_ERROR);
    let (exit, report) = json(td.path(), &[]);
    assert_eq!(exit, 1);
    // Both P1: the type checker's verdict (proof 3) outranks a syntax check's (proof 2).
    assert_eq!(rules(&report), ["floating-promise", "finally-overrides-error", "nested-ternary"]);
    assert_eq!(report["summary"]["total"], 3);
    assert_eq!(report["summary"]["by_priority"], serde_json::json!({ "P1": 2, "P2": 0, "P3": 1, "P4": 0 }));
    assert_eq!((report["findings"][2]["priority"].as_str(), report["findings"][2]["rank"].as_f64()), (Some("P3"), Some(50.0)));
    assert!(report["findings"][0].get("level").is_none(), "{report}");
    let out = slopzero(td.path(), &[]);
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(code(&out), 1);
    let blockers =
        "P1 blockers: 2 (finally-overrides-error: 1, floating-promise: 1); slopzero --only finally-overrides-error,floating-promise\n\n";
    assert!(text.starts_with(blockers), "{text}");
    assert!(text.contains("== Local: 3 finding(s) (P1: 2, P3: 1) ==\n\n-- P1 critical (2) --\n\nP1[floating-promise]: "), "{text}");
    assert!(text.contains("P1[finally-overrides-error]: "), "{text}");
    assert!(text.contains("slopzero: 3 finding(s) (P1: 2, P2: 0, P3: 1, P4: 0)"), "{text}");
    assert_eq!(text.matches("-- P1 critical").count(), 1, "{text}");
    assert!(text.contains("\n-- P3 medium (1) --\n\nP3[nested-ternary]: "), "{text}");
    assert!(!text.contains("\nBudget "), "{text}");
}

#[test]
fn budget_flag_and_config_control_limit_without_altering_exit_code() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/load.ts", LOST_ERROR);
    let (status, report) = json(td.path(), &[]);
    assert_eq!(status, 1);
    assert!(report["plan"]["budget"]["limit_ms"].is_null());
    assert_eq!(report["plan"]["budget"]["complete"], true);

    let (status, report) = json(td.path(), &["--budget", "20s"]);
    assert_eq!(status, 1);
    assert_eq!(report["plan"]["budget"]["limit_ms"], 20_000);
    assert_eq!(report["plan"]["budget"]["complete"], true);

    let out = slopzero(td.path(), &["--budget", "20s"]);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("\nBudget 20s: analysis "), "{text}");

    let (status, report) = json(td.path(), &["--budget", "1m"]);
    assert_eq!(status, 1);
    assert_eq!(report["plan"]["budget"]["limit_ms"], 60_000);

    let (status, report) = json(td.path(), &["--budget", "none"]);
    assert_eq!(status, 1);
    assert!(report["plan"]["budget"]["limit_ms"].is_null());

    write(td.path(), ".slopzero.toml", "budget = \"45s\"\n");
    let (status, report) = json(td.path(), &[]);
    assert_eq!(status, 1);
    assert_eq!(report["plan"]["budget"]["limit_ms"], 45_000);

    let (status, report) = json(td.path(), &["--budget", "10s"]);
    assert_eq!(status, 1);
    assert_eq!(report["plan"]["budget"]["limit_ms"], 10_000);
}

#[test]
fn list_rules_prints_the_registry() {
    let out = Command::new(env!("CARGO_BIN_EXE_slopzero")).arg("--list-rules").output().unwrap();
    assert_eq!(code(&out), 0);
    let text = String::from_utf8_lossy(&out.stdout);
    for id in ["parse-error", "swallowed-error", "side-effect-ternary", "then-truthiness", "unused-suppression"] {
        assert!(text.contains(id), "{id} missing from {text}");
    }
}

/// Only `src/front/` may name the parser and type checker crates, so an upgrade touches one directory:
/// the flow engines in `src/flow/` read only the `FlowBody`s it lowers.
#[test]
fn only_the_front_end_names_oxc_or_tsrs() {
    fn scan(dir: &Path, scanned: &mut Vec<String>, offenders: &mut Vec<String>) {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.ends_with("src/front") {
                continue;
            }
            if path.is_dir() {
                scan(&path, scanned, offenders);
            } else if fs::read_to_string(&path).map(|text| text.contains("oxc_") || text.contains("tsrs_")).unwrap() {
                offenders.push(path.display().to_string());
            } else {
                scanned.push(path.display().to_string());
            }
        }
    }
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let (mut scanned, mut offenders) = (Vec::new(), Vec::new());
    scan(&src, &mut scanned, &mut offenders);
    assert!(offenders.is_empty(), "outside src/front: {offenders:?}");
    for engine in ["flow/interp.rs", "flow/effects.rs", "flow/platform.rs"] {
        assert!(scanned.contains(&src.join(engine).display().to_string()), "{engine} was not scanned");
    }
}

const ROUTE: &str = "export function route(kind: string, n: number) {\n  if (kind === 'a') {\n    return n\n  }\n  if (kind === 'b') {\n    for (let i = 0; i < n; i++) {\n      if (i > 3) return i\n    }\n  }\n  return 0\n}\n";
const ROUTE_BRANCH: &str = "  if (kind === 'c') {\n    while (n > 0) {\n      if (n % 2 === 0) {\n        n -= 2\n      } else {\n        n -= 1\n      }\n    }\n  }\n  return 0\n}\n";

#[test]
fn a_function_that_grew_complex_is_reported_with_its_base_score() {
    let td = repo(&[("src/route.ts", ROUTE)]);
    let dir = td.path();
    write(dir, "src/route.ts", &ROUTE.replace("  return 0\n}\n", ROUTE_BRANCH));
    let (_, report) = json(dir, &["--diff", "main", "--fail-on", "none"]);
    assert_eq!(rules(&report), ["complexity-regression"], "{report}");
    let finding = &report["findings"][0];
    assert_eq!(finding["message"], "cognitive complexity rose from 7 to 14");
    assert_eq!(finding["witness"][0]["note"], "scored 7 at base");
    let (_, report) = json(dir, &["--fail-on", "none"]);
    assert_eq!(rules(&report), Vec::<String>::new(), "a full scan has no base to compare with");
}

const ADD_TEST: &str = "import { add } from './add'\n\ntest('adds', () => {\n  expect(add(1, 2)).toBe(3)\n  expect(add(2, 2)).toBe(4)\n  expect(add(0, 0)).toBe(0)\n})\n";

#[test]
fn a_test_that_loses_assertions_is_reported_with_the_removed_ones() {
    let td = repo(&[("src/add.ts", CLEAN), ("src/add.test.ts", ADD_TEST)]);
    let dir = td.path();
    write(dir, "src/add.test.ts", &ADD_TEST.replace("toBe(3)", "toBe(3.0)"));
    let (_, report) = json(dir, &["--diff", "main", "--fail-on", "none"]);
    assert_eq!(rules(&report), Vec::<String>::new(), "a changed assertion is not a deleted one");
    write(dir, "src/add.test.ts", &ADD_TEST.replace("  expect(add(2, 2)).toBe(4)\n  expect(add(0, 0)).toBe(0)\n", ""));
    let (_, report) = json(dir, &["--diff", "main", "--fail-on", "none"]);
    assert_eq!(rules(&report), ["deleted-assertion"], "{report}");
    let finding = &report["findings"][0];
    assert_eq!(finding["message"], "the test 'adds' lost 2 of its 3 assertions");
    let lines: Vec<_> = finding["witness"].as_array().unwrap().iter().map(|w| w["span"]["line"].as_u64().unwrap()).collect();
    assert_eq!(lines, [5, 6]);
}

#[test]
fn a_change_too_large_to_review_is_reported_once() {
    let td = repo(&[("src/index.ts", CLEAN)]);
    let dir = td.path();
    let long: String = (0..2_600).map(|i| format!("export const value{i} = {i}\n")).collect();
    write(dir, "src/index.test.ts", &long);
    let (_, report) = json(dir, &["--diff", "main", "--only", "pr-oversized", "--fail-on", "none"]);
    assert_eq!(rules(&report), Vec::<String>::new(), "test code does not count");
    write(dir, "src/values.ts", &long);
    let (_, report) = json(dir, &["--diff", "main", "--only", "pr-oversized", "--fail-on", "none"]);
    assert_eq!(rules(&report), ["pr-oversized"], "{report}");
    assert_eq!(report["findings"][0]["path"], "src/values.ts");
    fs::remove_file(dir.join("src/values.ts")).unwrap();
    for i in 0..101 {
        write(dir, &format!("src/part{i}.ts"), &format!("export const part = {i}\n"));
    }
    let (_, report) = json(dir, &["--diff", "main", "--only", "pr-oversized", "--fail-on", "none"]);
    assert_eq!(rules(&report), ["pr-oversized"], "{report}");
}

const SIZE_OF: &str = "declare const cache: Map<string, number>\ndeclare function measure(key: string): number\n\nexport function sizeOf(key: string) {\n  let size = cache.get(key)\n  if (size === undefined) {\n    size = measure(key)\n    cache.set(key, size)\n  }\n  console.debug(key, size)\n  return size * 2\n}\n";

#[test]
fn a_new_copy_of_duplicated_code_is_reported_at_the_copy() {
    let td = repo(&[("src/a.ts", SIZE_OF), ("src/b.ts", &SIZE_OF.replace("sizeOf", "lengthOf"))]);
    let dir = td.path();
    write(dir, "src/c.ts", &SIZE_OF.replace("sizeOf", "widthOf"));
    let (_, report) = json(dir, &["--diff", "main", "--fail-on", "none"]);
    assert_eq!(rules(&report), ["duplicate-code"], "{report}");
    let finding = &report["findings"][0];
    assert_eq!((finding["status"].as_str(), finding["path"].as_str()), (Some("worsened"), Some("src/c.ts")));
    assert_eq!((finding["measure"].as_u64(), finding["base_measure"].as_u64()), (Some(3), Some(2)));

    // Two copies of a fragment are not yet a class; the third makes one, reported at itself.
    let fragment = |name: &str, lead: &str| SIZE_OF.replace("sizeOf", name).replace("  return size * 2\n", &format!("  return {lead}\n"));
    let td = repo(&[("src/a.ts", &fragment("sizeOf", "size")), ("src/b.ts", &fragment("lengthOf", "[size]"))]);
    let dir = td.path();
    write(dir, "src/c.ts", &fragment("widthOf", "{ size }"));
    let (_, report) = json(dir, &["--diff", "main", "--fail-on", "none"]);
    assert_eq!(rules(&report), ["duplicate-code"], "{report}");
    let finding = &report["findings"][0];
    assert_eq!((finding["status"].as_str(), finding["path"].as_str()), (Some("new"), Some("src/c.ts")));
}

const SCARRED: &str = "export function load(read: () => string) {\n  try {\n    return read()\n  } catch {}\n  try {\n    return read()\n  } catch {}\n  return ''\n}\n";

/// A repo whose `main` holds `src/load.ts` with `text`, changed once per subject in `commits`.
fn patched(text: &str, commits: &[&str]) -> TempDir {
    let td = repo(&[("src/load.ts", text)]);
    git(td.path(), &["checkout", "-q", "main"]);
    for (i, subject) in commits.iter().enumerate() {
        write(td.path(), "src/load.ts", &format!("{text}// {i}\n"));
        commit(td.path(), subject);
    }
    td
}

/// The `patch-pileup` findings, with the `swallowed-error` findings that mark the file as patched turned on.
fn pileups(dir: &Path, args: &[&str]) -> Vec<serde_json::Value> {
    let (_, report) = json(dir, &[args, &["--only", "patch-pileup,swallowed-error", "--fail-on", "none"]].concat());
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "patch-pileup").cloned().collect()
}

#[test]
fn a_scarred_file_patched_again_and_again_is_reported() {
    let fixes = [
        "fix: empty input",
        "Fix the race condition on reload",
        "hotfix",
        "Add a fallback for old files",
        "fix(load): retry",
        "Handle the edge case of a BOM",
    ];
    let td = patched(SCARRED, &fixes);
    let found = pileups(td.path(), &[]);
    assert_eq!(found.len(), 1, "{found:?}");
    let finding = &found[0];
    assert_eq!(finding["measure"], 6);
    let notes: Vec<&str> = finding["witness"].as_array().unwrap().iter().map(|w| w["note"].as_str().unwrap()).collect();
    assert_eq!(notes.len(), fixes.len());
    for (note, subject) in notes.iter().zip(fixes.iter().rev()) {
        assert!(note.ends_with(subject), "{note} should include {subject}");
    }

    git(td.path(), &["checkout", "-q", "-b", "another-fix"]);
    write(td.path(), "src/load.ts", &format!("{SCARRED}// again\n"));
    commit(td.path(), "fix: another workaround");
    let found = pileups(td.path(), &["--diff", "main"]);
    assert_eq!(found[0]["status"], "worsened", "{found:?}");

    let features = ["Add loading", "Support streams", "Rename the reader", "Document load", "Add a cache", "Test the loader"];
    let td = patched(SCARRED, &features);
    assert!(pileups(td.path(), &[]).is_empty(), "feature commits are not patches");
    git(td.path(), &["checkout", "-q", "-b", "rework"]);
    for i in 0..4 {
        write(
            td.path(),
            "src/load.ts",
            &format!(
                "{SCARRED}// rework {i}
"
            ),
        );
        commit(td.path(), &format!("Rework step {i}"));
    }
    assert_eq!(
        pileups(td.path(), &["--diff", "main"]).len(),
        0,
        "one PR branch's own commits collapse and do not count as repeated historical patches"
    );
    assert!(pileups(patched(CLEAN, &fixes).path(), &[]).is_empty(), "clean code carries no marks");

    let plain = TempDir::new().unwrap();
    write(plain.path(), "src/load.ts", SCARRED);
    assert!(pileups(plain.path(), &[]).is_empty(), "outside git there is no history");
}

#[test]
fn files_that_always_change_together_without_an_import_are_coupled() {
    let td = repo(&[
        ("src/cart.ts", "export const cart = 0\n"),
        ("src/invoice.ts", "export const invoice = 0\n"),
        ("src/en.ts", "export const greeting = 'hi'\n"),
        ("src/hu.ts", "export const greeting = 'szia'\n"),
    ]);
    let dir = td.path();
    git(dir, &["checkout", "-q", "main"]);
    for i in 0..5 {
        write(dir, "src/cart.ts", &format!("export const cart = {i}\n"));
        write(dir, "src/invoice.ts", &format!("export const invoice = {i}\n"));
        commit(dir, &format!("Change pricing {i}"));
        write(dir, "src/en.ts", &format!("export const greeting = 'hi {i}'\n"));
        write(dir, "src/hu.ts", &format!("export const greeting = 'szia {i}'\n"));
        commit(dir, &format!("Reword the greeting {i}"));
    }
    let (_, report) = json(dir, &["--only", "temporal-coupling", "--fail-on", "none"]);
    assert_eq!(rules(&report), ["temporal-coupling"], "locale tables of one shape are kept in step on purpose: {report}");
    let finding = &report["findings"][0];
    assert_eq!((finding["path"].as_str(), finding["witness"][0]["path"].as_str()), (Some("src/cart.ts"), Some("src/invoice.ts")));

    write(dir, "src/invoice.ts", "import { cart } from './cart'\nexport const invoice = cart\n");
    commit(dir, "Link the invoice to the cart");
    let (_, report) = json(dir, &["--only", "temporal-coupling", "--fail-on", "none"]);
    assert_eq!(rules(&report), Vec::<String>::new(), "an import explains the shared commits");
}

const IGNORED: &str = "export function load(read: () => string) {\n  // slopzero-ignore swallowed-error: the cache is optional\n  try {\n    return read()\n  } catch {\n    return ''\n  }\n}\n";

#[test]
fn an_added_suppression_is_reported_and_a_moved_one_is_not() {
    let td = repo(&[("src/load.ts", IGNORED)]);
    let dir = td.path();
    write(dir, "src/load.ts", &format!("// Reads text.\n\n{IGNORED}"));
    let (_, report) = json(dir, &["--diff", "main", "--only", "suppression-added", "--fail-on", "none"]);
    assert_eq!(rules(&report), Vec::<String>::new(), "{report}");
    write(dir, "src/other.ts", &IGNORED.replace("load", "loadOther"));
    let (_, report) = json(dir, &["--diff", "main", "--only", "suppression-added", "--fail-on", "none"]);
    assert_eq!(rules(&report), ["suppression-added"], "{report}");
    assert_eq!(report["findings"][0]["path"], "src/other.ts");
}

/// The messages of `rule` when the worktree writes `head` over the `base` committed on `main`.
fn delta_messages(base: &[(&str, &str)], head: &[(&str, &str)], rule: &str) -> Vec<String> {
    delta_removing(base, head, &[], rule)
}

/// `delta_messages`, with the worktree also deleting `removed`.
fn delta_removing(base: &[(&str, &str)], head: &[(&str, &str)], removed: &[&str], rule: &str) -> Vec<String> {
    let td = repo(base);
    for (path, text) in head {
        write(td.path(), path, text);
    }
    for path in removed {
        fs::remove_file(td.path().join(path)).unwrap();
    }
    let (_, report) = json(td.path(), &["--diff", "main", "--only", rule, "--fail-on", "none"]);
    report["findings"].as_array().unwrap().iter().map(|f| f["message"].as_str().unwrap().to_string()).collect()
}

const STRICT: &str = "{ \"compilerOptions\": { \"strict\": true, \"noUncheckedIndexedAccess\": true } }\n";

#[test]
fn weakening_a_tsconfig_fails_the_change() {
    let loose = "{ \"compilerOptions\": { \"strict\": false } }\n";
    let found = delta_messages(&[("tsconfig.json", STRICT), ("src/add.ts", CLEAN)], &[("tsconfig.json", loose)], "strictness-regression");
    assert_eq!(found, ["`noUncheckedIndexedAccess` was on at base and is off now", "`strict` was on at base and is off now"]);
    let moved = [("tsconfig.json", "{ \"extends\": \"./tsconfig.base.json\" }\n"), ("tsconfig.base.json", STRICT)];
    assert_eq!(delta_messages(&[("tsconfig.json", STRICT)], &moved, "strictness-regression"), Vec::<String>::new());
    let td =
        repo(&[("tsconfig.json", STRICT), ("src/add.ts", CLEAN), (".slopzero.toml", "[rules]\n\"strictness-regression\" = \"off\"\n")]);
    write(td.path(), "tsconfig.json", loose);
    assert_eq!(code(&slopzero(td.path(), &["--diff", "main", "--only", "strictness-regression"])), 0, "the base config can turn it off");
    let td = repo(&[("tsconfig.json", STRICT), ("src/add.ts", CLEAN)]);
    write(td.path(), "tsconfig.json", loose);
    assert_eq!(code(&slopzero(td.path(), &["--diff", "main", "--only", "strictness-regression"])), 1, "a P1 by default");
}

#[test]
fn strictness_follows_the_winning_base_through_every_config() {
    let td = repo(&[("src/add.ts", CLEAN)]);
    let dir = td.path();
    write(dir, "tsconfig.json", r#"{"extends":["./tsconfig.defaults","./tsconfig.0"]}"#);
    write(dir, "tsconfig.defaults.json", r#"{"compilerOptions":{"strict":false}}"#);
    for level in 0..32 {
        write(dir, &format!("tsconfig.{level}.json"), &format!(r#"{{"extends":"./tsconfig.{}"}}"#, level + 1));
    }
    write(dir, "tsconfig.32.json", r#"{"extends":"./configs/base"}"#);
    write(dir, "configs/base.json", r#"{"extends":"./strict.json"}"#);
    write(dir, "configs/strict.json", r#"{"compilerOptions":{"strict":true}}"#);
    commit(dir, "inherit strict");
    let args = ["--diff", "HEAD", "--only", "strictness-regression", "--fail-on", "none"];
    write(dir, "configs/strict.json", r#"{"compilerOptions":{"strict":false}}"#);
    let (_, report) = json(dir, &args);
    let findings = report["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 34);
    assert!(findings.iter().any(|f| f["path"] == "tsconfig.json"));
    write(dir, "configs/strict.json", r#"{"compilerOptions":{"strict":true}}"#);
    write(dir, "tsconfig.defaults.json", r#"{"compilerOptions":{"strict":true}}"#);
    assert!(rules(&json(dir, &args).1).is_empty());
    write(dir, "tsconfig.json", r#"{"extends":"./tsconfig.0","compilerOptions":{"noImplicitAny":false}}"#);
    assert_eq!(rules(&json(dir, &args).1), ["strictness-regression"]);
}

const PAY: &str = "import { assert } from './assert'\n\nexport function pay(amount: number) {\n  assert(amount > 0, 'amount must be positive')\n  return amount * 100\n}\n";
const ASSERT: &str = "export function assert(ok: boolean, message: string): asserts ok {\n  if (!ok) throw new Error(message)\n}\n";

#[test]
fn a_deleted_invariant_is_reported_unless_a_check_replaces_it() {
    let base = [("src/pay.ts", PAY), ("src/assert.ts", ASSERT)];
    let dropped = PAY.replace("  assert(amount > 0, 'amount must be positive')\n", "");
    let found = delta_messages(&base, &[("src/pay.ts", &dropped)], "deleted-invariant");
    assert_eq!(found, ["`pay` lost 1 check(s) with nothing in their place: assert"]);
    let replaced =
        PAY.replace("assert(amount > 0, 'amount must be positive')", "if (amount <= 0) throw new Error('amount must be positive')");
    assert_eq!(delta_messages(&base, &[("src/pay.ts", &replaced)], "deleted-invariant"), Vec::<String>::new());
}

const PARSE: &str =
    "export function parse(text: string) {\n  if (text === '') throw new Error('the input is empty')\n  return text.trim()\n}\n";

#[test]
fn a_throw_turned_into_a_warning_is_reported() {
    let base = [("src/parse.ts", PARSE)];
    let warns = PARSE.replace("throw new Error('the input is empty')", "{\n    console.warn('the input is empty')\n    return\n  }");
    let found = delta_messages(&base, &[("src/parse.ts", &warns)], "softened-failure");
    assert_eq!(found, ["`parse` throws 1 time(s) less and logs a warning instead"]);
    let rethrows = PARSE.replace("throw new Error('the input is empty')", "throw new RangeError('the input is empty')");
    assert_eq!(delta_messages(&base, &[("src/parse.ts", &rethrows)], "softened-failure"), Vec::<String>::new());
}

const SAVE: &str = "declare function send(path: string, body: object): Promise<Response>

export async function saveUser(user: { id: string; name: string }) {
  const body = { id: user.id, name: user.name.trim() }
  if (body.name === '') throw new Error('a user needs a name')
  const response = await send('/users', body)
  if (!response.ok) throw new Error(`saving failed: ${response.status}`)
  return response.status
}

export async function saveTeam(team: { id: string; name: string }) {
  const payload = { id: team.id, name: team.name.trim() }
  if (payload.name === '') throw new Error('a team needs a name')
  const result = await send('/teams', payload)
  if (!result.ok) throw new Error(`saving failed: ${result.status}`)
  return result.status
}
";

#[test]
fn fixing_one_copy_of_duplicated_code_is_reported() {
    let base = [("src/save.ts", SAVE)];
    let one = SAVE.replacen(
        "if (!response.ok) throw new Error(`saving failed: ${response.status}`)",
        "if (response.status >= 400) throw new Error(`saving failed: ${response.status}`)",
        1,
    );
    assert_eq!(
        delta_messages(&base, &[("src/save.ts", &one)], "asymmetric-clone-edit"),
        ["`saveUser` changed, but its copy `saveTeam` did not"]
    );
    let both = one.replace("if (!result.ok)", "if (result.status >= 400)");
    assert_eq!(delta_messages(&base, &[("src/save.ts", &both)], "asymmetric-clone-edit"), Vec::<String>::new());
}

const GREET: &str = "export type Options = { name?: string; loud?: boolean }\n\nexport function greet(name?: string, punctuation = '!') {\n  return `Hello, ${name ?? 'you'}${punctuation}`\n}\n";

#[test]
fn a_contract_made_stricter_or_looser_is_reported() {
    let base = [("src/greet.ts", GREET)];
    let required = GREET.replace("name?: string;", "name: string;").replace("greet(name?: string,", "greet(name: string | undefined,");
    assert_eq!(
        delta_messages(&base, &[("src/greet.ts", &required)], "optionality-regression"),
        ["`Options.name` was optional and is required now", "`name` of `greet` was optional and is required now"]
    );
    let widened = GREET.replace("greet(name?: string,", "greet(name?: any,");
    assert_eq!(
        delta_messages(&base, &[("src/greet.ts", &widened)], "type-widening-regression"),
        ["`name` of `greet` widened from `string` to `any`"]
    );
    let quieter = GREET.replace("punctuation = '!'", "punctuation = '.'");
    assert_eq!(
        delta_messages(&base, &[("src/greet.ts", &quieter)], "default-changed"),
        ["the default of `punctuation` in `greet` changed from `'!'` to `'.'`"]
    );
    let unchanged = GREET.replace("'you'", "'friend'");
    for rule in ["optionality-regression", "type-widening-regression", "default-changed"] {
        assert_eq!(delta_messages(&base, &[("src/greet.ts", &unchanged)], rule), Vec::<String>::new(), "{rule}");
    }
}

const BOX: &str = "export function box(width: number, height: number, depth: number) {\n  return width * height * depth\n}\n";

#[test]
fn a_fourth_parameter_and_a_new_async_are_reported() {
    let base = [("src/box.ts", BOX)];
    let bolted = BOX.replace("depth: number)", "depth: number, scale: number)").replace("* depth", "* depth * scale");
    assert_eq!(delta_messages(&base, &[("src/box.ts", &bolted)], "bolted-on-parameter"), ["`box` grows from 3 to 4 parameters"]);
    let options = BOX.replace("(width: number, height: number, depth: number)", "(width: number, height: number)").replace(" * depth", "");
    assert_eq!(delta_messages(&base, &[("src/box.ts", &options)], "bolted-on-parameter"), Vec::<String>::new());
    let awaited = BOX.replace("export function", "export async function");
    assert_eq!(
        delta_messages(&base, &[("src/box.ts", &awaited)], "sync-to-async"),
        ["`box` is `async` now; it returned its value directly at base"]
    );
    assert_eq!(delta_messages(&base, &[("src/box.ts", &bolted)], "sync-to-async"), Vec::<String>::new());
}

const TWO_TESTS: &str = "import { expect, test } from 'vitest'\nimport { add } from './add'\n\ntest('adds', () => {\n  expect(add(1, 2)).toBe(3)\n})\n\ntest('adds negatives', () => {\n  expect(add(-1, -2)).toBe(-3)\n})\n";

#[test]
fn deleting_tests_is_reported_unless_they_moved() {
    let base = [("src/add.ts", CLEAN), ("src/add.test.ts", TWO_TESTS)];
    assert_eq!(delta_removing(&base, &[], &["src/add.test.ts"], "deleted-test"), ["this change deletes a test file with 2 test(s)"]);
    let fewer = TWO_TESTS.replace("\ntest('adds negatives', () => {\n  expect(add(-1, -2)).toBe(-3)\n})\n", "");
    assert_eq!(delta_messages(&base, &[("src/add.test.ts", &fewer)], "deleted-test"), ["this change removes 1 test(s): `adds negatives`"]);
    assert_eq!(delta_removing(&base, &[("src/math.test.ts", TWO_TESTS)], &["src/add.test.ts"], "deleted-test"), Vec::<String>::new());
}

const CACHE: &str = "/** Fills itself on first use: see `loadCache`. */\nexport function readCache(key: string) {\n  return loadCache()[key]\n}\n\nfunction loadCache(): Record<string, string> {\n  return { a: '1' }\n}\n";

#[test]
fn a_comment_naming_a_removed_function_is_reported() {
    let base = [("src/cache.ts", CACHE)];
    let inlined = CACHE
        .replace("loadCache()[key]", "({ a: '1' } as Record<string, string>)[key]")
        .replace("\nfunction loadCache(): Record<string, string> {\n  return { a: '1' }\n}\n", "");
    assert_eq!(
        delta_messages(&base, &[("src/cache.ts", &inlined)], "stale-comment-reference"),
        ["this comment names `loadCache`, which this change removed"]
    );
    let renamed = CACHE.replace("loadCache", "fillCache");
    assert_eq!(delta_messages(&base, &[("src/cache.ts", &renamed)], "stale-comment-reference"), Vec::<String>::new());
}

const PRICES: &str = "export function total(prices: number[]) {\n  return prices.reduce((sum, p) => sum + p, 0)\n}\n";
const CHECKOUT: &str = "import { total } from './prices'\n\nexport function checkout(prices: number[]) {\n  return total(prices)\n}\n";

#[test]
fn a_new_export_only_one_other_module_uses_is_reported() {
    let base = [("src/prices.ts", PRICES), ("src/checkout.ts", CHECKOUT)];
    let added = format!("{PRICES}\nexport function receipt(prices: number[]) {{\n  return prices.map((p) => `${{p}}`).join('\\n')\n}}\n");
    let used = CHECKOUT
        .replace("import { total }", "import { receipt, total }")
        .replace("return total(prices)", "return [total(prices), receipt(prices)]");
    assert_eq!(
        delta_messages(&base, &[("src/prices.ts", &added), ("src/checkout.ts", &used)], "misplaced-export"),
        ["`receipt` is new here, unused here, and only `src/checkout.ts` imports it"]
    );
    let own = format!("{added}\nexport function printed(prices: number[]) {{\n  return receipt(prices).length\n}}\n");
    assert_eq!(delta_messages(&base, &[("src/prices.ts", &own), ("src/checkout.ts", &used)], "misplaced-export"), Vec::<String>::new());
}

const REPORT: &str = "export function report(rows: string[][]) {\n  const header = rows[0] ?? []\n  const body = rows.slice(1)\n  const lines = body.map((r) => r.join(','))\n  const width = header.length\n  const title = `${width} columns`\n  return [title, ...lines].join('\\n')\n}\n";

#[test]
fn a_function_moved_and_rewritten_at_once_is_reported() {
    let base = [("src/report.ts", REPORT), ("src/main.ts", "import { report } from './report'\n\nconsole.info(report([]))\n")];
    let rewritten = REPORT
        .replace(
            "  const width = header.length\n  const title = `${width} columns`\n",
            "  const title = `${header.length} columns, ${body.length} rows`\n",
        )
        .replace("r.join(',')", "r.join(';')");
    let head = [("src/table.ts", rewritten.as_str()), ("src/main.ts", "import { report } from './table'\n\nconsole.info(report([]))\n")];
    let found = delta_removing(&base, &head, &["src/report.ts"], "moved-and-modified");
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].starts_with("`report` moved from `src/report.ts` and kept only"), "{found:?}");
    let moved = [("src/table.ts", REPORT), ("src/main.ts", "import { report } from './table'\n\nconsole.info(report([]))\n")];
    assert_eq!(delta_removing(&base, &moved, &["src/report.ts"], "moved-and-modified"), Vec::<String>::new());
}

fn node(args: &[&str], dir: &Path) -> Output {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let script = root.join(args[0]);
    Command::new("node").arg(script).args(&args[1..]).current_dir(dir).env("SLOPZERO_BIN", env!("CARGO_BIN_EXE_slopzero")).output().unwrap()
}

#[test]
fn the_npm_launcher_runs_the_binary_and_passes_its_exit_code() {
    let td = TempDir::new().unwrap();
    let launcher = "npm/slopzero/bin/slopzero.mjs";
    let out = node(&[launcher, "--list-rules"], td.path());
    assert_eq!(code(&out), 0);
    assert!(String::from_utf8_lossy(&out.stdout).contains("patch-pileup"));
    write(td.path(), "src/ok.ts", CLEAN);
    assert_eq!(code(&node(&[launcher, "."], td.path())), 0);
    write(td.path(), "src/load.ts", LOST_ERROR);
    assert_eq!(code(&node(&[launcher, "."], td.path())), 1);
    assert_eq!(code(&node(&[launcher, "--only", "no-such-rule"], td.path())), 2);

    assert_eq!(code(&node(&["scripts/prepare-npm.mjs", "--check-sync"], td.path())), 0);
    let targets = ["x86_64-unknown-linux-musl", "aarch64-unknown-linux-musl", "aarch64-apple-darwin", "x86_64-apple-darwin"];
    for target in targets {
        write(td.path(), &format!("binaries/{target}/slopzero"), "binary");
    }
    write(td.path(), "binaries/x86_64-pc-windows-msvc/slopzero.exe", "binary");
    let out = node(&["scripts/prepare-npm.mjs", "--binaries", "binaries", "--out", "dist"], td.path());
    assert_eq!(code(&out), 0, "{}", String::from_utf8_lossy(&out.stderr));
    let manifest = |name: &str| -> serde_json::Value {
        serde_json::from_str(&fs::read_to_string(td.path().join(format!("dist/{name}/package.json"))).unwrap()).unwrap()
    };
    let windows = manifest("slopzero-win32-x64");
    assert_eq!(windows["name"], "@nitedani/slopzero-win32-x64");
    assert_eq!((windows["os"][0].as_str(), windows["cpu"][0].as_str()), (Some("win32"), Some("x64")));
    assert!(td.path().join("dist/slopzero-win32-x64/bin/slopzero.exe").is_file());
    assert!(td.path().join("dist/slopzero-darwin-arm64/bin/slopzero").is_file());
    let meta = manifest("slopzero");
    assert_eq!(meta["version"], env!("CARGO_PKG_VERSION"));
    assert_eq!(meta["optionalDependencies"]["@nitedani/slopzero-linux-arm64"], env!("CARGO_PKG_VERSION"));
    let readme = fs::read_to_string(td.path().join("dist/slopzero/README.md")).unwrap();
    let tag = format!("v{}", env!("CARGO_PKG_VERSION"));
    for theme in ["light", "dark"] {
        assert!(readme.contains(&format!("https://raw.githubusercontent.com/nitedani/slopzero/{tag}/assets/wordmark-{theme}.png")));
    }
    for path in ["docs/cli.md#output", "docs/rules.md", ".github/workflows/slopzero.yml", "LICENSE"] {
        assert!(readme.contains(&format!("](https://github.com/nitedani/slopzero/blob/{tag}/{path})")));
    }
    assert!(!readme.contains("\"assets/"));
    assert!(readme.contains("](https://eslint.org/"));
}

#[test]
fn a_cargo_build_never_checks_for_updates() {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/ok.ts", CLEAN);
    let cache = td.path().join("cache");
    let mut command = Command::new(env!("CARGO_BIN_EXE_slopzero"));
    for name in ["CI", "GITHUB_ACTIONS", "BUILDKITE", "GITLAB_CI", "CIRCLECI", "JENKINS_URL", "SLOPZERO_NO_UPDATE"] {
        command.env_remove(name);
    }
    let out = command.current_dir(td.path()).env("XDG_CACHE_HOME", &cache).output().unwrap();
    assert_eq!(code(&out), 0);
    assert!(!cache.exists(), "a binary under target/ wrote its update stamp");
}

#[test]
fn update_fails_with_exit_2_unless_quiet() {
    let update = |args: &[&str]| Command::new(env!("CARGO_BIN_EXE_slopzero")).args(args).env("PATH", "").output().unwrap();
    let out = update(&["--update"]);
    assert_eq!(code(&out), 2);
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot run curl"), "{}", String::from_utf8_lossy(&out.stderr));
    let out = update(&["--update", "--quiet"]);
    assert_eq!((code(&out), out.stdout.len(), out.stderr.len()), (0, 0, 0));
}

#[test]
fn the_npm_launcher_prefers_a_newer_updated_binary() {
    let td = TempDir::new().unwrap();
    let bin = td.path().join("cache/slopzero/bin");
    fs::create_dir_all(&bin).unwrap();
    fs::copy(env!("CARGO_BIN_EXE_slopzero"), bin.join(if cfg!(windows) { "slopzero.exe" } else { "slopzero" })).unwrap();
    let launcher = Path::new(env!("CARGO_MANIFEST_DIR")).join("npm/slopzero/bin/slopzero.mjs");
    let run = || {
        let mut command = Command::new("node");
        command.arg(&launcher).arg("--list-rules").env_remove("SLOPZERO_BIN");
        command.env("XDG_CACHE_HOME", td.path().join("cache")).env("LOCALAPPDATA", td.path().join("cache")).output().unwrap()
    };
    fs::write(bin.join("version"), "999.0.0\n").unwrap();
    assert_eq!(code(&run()), 0);
    // An older update falls back to the platform package, which isn't installed here.
    fs::write(bin.join("version"), "0.0.0\n").unwrap();
    let out = run();
    assert_eq!(code(&out), 2);
    assert!(String::from_utf8_lossy(&out.stderr).contains("is not installed"), "{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn json_head_names_the_commit_the_worktree_is_on() {
    let td = repo(&[("src/ok.ts", CLEAN)]);
    let out = Command::new("git").args(["rev-parse", "HEAD"]).current_dir(td.path()).output().unwrap();
    let sha = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert_eq!(sha.len(), 40);
    assert_eq!(json(td.path(), &[]).1["head"], sha.as_str());
    assert_eq!(json(td.path(), &["--diff", "main"]).1["head"], sha.as_str());
    let outside = TempDir::new().unwrap();
    write(outside.path(), "src/ok.ts", CLEAN);
    assert_eq!(json(outside.path(), &[]).1["head"], "worktree");
}

#[test]
fn html_is_one_self_contained_page_with_every_text_escaped() {
    let td = TempDir::new().unwrap();
    let wide = "export function wide(a: string, b: string, c: string, d: string, e: string, f: string) {\n  return [a, b, c, d, e, f].join(a == b ? '' : ',')\n}\n";
    write(td.path(), "src/<img src=x onerror=alert(1)>.ts", wide);
    write(td.path(), "src/load.ts", LOST_ERROR);
    let out = slopzero(td.path(), &["--format", "html"]);
    assert_eq!(code(&out), 1, "the exit code does not depend on the format");
    let html = String::from_utf8(out.stdout).unwrap();
    assert!(html.starts_with("<!doctype html>\n<html lang=\"en\">") && html.ends_with("</html>\n"), "{html}");
    for part in [
        "<section id=\"summary\">",
        "<dt>Files analyzed</dt><dd>2</dd>",
        "<section id=\"targets\">",
        "<details class=\"target\"><summary><span class=\"badge p3\">P3</span> <code>src/&lt;img src=x onerror=alert(1)&gt;.ts</code>",
        "<summary>1 local finding inside</summary>",
        "<input type=\"search\" id=\"q\"",
        "<script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">",
        "<script type=\"application/gzip+base64\" id=\"slopzero-view-gz\">",
        "<dt>Git history</dt><dd>Unavailable</dd>",
    ] {
        assert!(html.contains(part), "{part} in {html}");
    }
    let data_gz =
        html.split_once("<script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">").unwrap().1.split_once("</script>").unwrap().0;
    let data_raw = base64::Engine::decode(&base64::engine::general_purpose::STANDARD, data_gz).unwrap();
    let decoded: serde_json::Value = serde_json::from_reader(flate2::read::GzDecoder::new(data_raw.as_slice())).unwrap();
    assert!(
        decoded["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "finally-overrides-error"),
        "expected finally-overrides-error in decoded #slopzero-data-gz"
    );
    assert!(!html.contains("<section id=\"local\">"), "dead local section removed");
    let panel = html.split_once(r#"<section id="summary">"#).unwrap().1.split_once("</section>").unwrap().0;
    assert!(!panel.contains("<pre>") && !panel.contains("slopzero:") && !panel.contains("P1 blockers"), "{panel}");
    assert_eq!(panel.matches("Files analyzed").count(), 1);
    // Keep auto-sized agent frames independent of viewport height.
    let css = include_str!("../src/output/report.css");
    assert!(!css.contains("vh"));
    assert!(!html.contains("<img"), "a path is text, never markup: {html}");
    let fonts = "url(data:font/woff2;base64,";
    assert_eq!(html.matches(fonts).count(), 2);
    let html_no_fonts = html.replace(fonts, "").replace(include_str!("../assets/fonts/OFL.txt"), "");
    for external in ["<link", "<script src", "@import", "url(", "http://", "https://"] {
        assert!(!html_no_fonts.contains(external), "{external}: the page loads nothing from elsewhere");
    }
    for tag in ["section", "details", "table", "ul", "script", "style"] {
        assert_eq!(html.matches(&format!("<{tag}")).count(), html.matches(&format!("</{tag}>")).count(), "<{tag}> is closed");
    }
}

#[test]
fn help_is_universal_and_documents_polyglot_html_json() {
    let td = TempDir::new().unwrap();
    let out = slopzero(td.path(), &["--help"]);
    assert_eq!(code(&out), 0);
    let help = String::from_utf8(out.stdout).unwrap();
    assert!(!help.contains("T3 Code"), "help must not contain vendor bias: {help}");
    for removed in ["--lane", "--summary", "--top", "--sort", "--compact"] {
        assert!(!help.contains(removed), "removed flag {removed} still in help: {help}");
    }
    for required in [
        "AI AGENTS: ALWAYS run `slopzero --format html > report.html` ONCE",
        "NEVER run slopzero twice for json + text",
        "--budget <DURATION>",
        "For AI agents (hard rule)",
        "Which command to run",
        "slopzero --format html > report.html",
        "slopzero --format json --budget 60s > report.json",
        "Reading the report from a program",
        "<script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">",
        "plan.budget",
        "Exit codes",
    ] {
        assert!(help.contains(required), "{required} missing from help: {help}");
    }
    let top_lines: String = help.lines().take(12).collect::<Vec<_>>().join("\n");
    assert!(
        top_lines.contains("--format html") && top_lines.contains("slopzero-data-gz"),
        "hard AI agent HTML instruction must appear at the top of --help so head truncation cannot hide it:\n{top_lines}"
    );
}

#[test]
fn an_incomplete_scan_cannot_claim_full_health() {
    let td = TempDir::new().unwrap();
    write(td.path(), "broken.ts", "export const missing = ;");
    let (_, summary) = json(td.path(), &[]);
    assert_eq!(summary["files"]["unparsed"], 1);
    assert!(summary["summary"]["health"].is_null());
    let text = slopzero(td.path(), &[]);
    assert!(String::from_utf8(text.stdout).unwrap().contains("incomplete scan"));
}

#[test]
fn fix_flag_applies_verified_patches_and_conflicts_with_diff() {
    let td = repo(&[("src/app.ts", "export function names(groups: string[][]) {\n  return groups.map((g) => g).flat()\n}\n")]);
    let dir = td.path();
    let conflict = slopzero(dir, &["--fix", "--diff", "main"]);
    assert_eq!(code(&conflict), 2, "--fix must conflict with --diff");

    let out = slopzero(dir, &["--fix", "--only", "redundant-array-pass", "--fail-on", "p4"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("applied 1 verified fix(es) across 1 file(s)"), "{stderr}");
    let updated = fs::read_to_string(dir.join("src/app.ts")).unwrap();
    assert!(updated.contains("groups.flatMap((g) => g)"), "{updated}");

    let rescan = slopzero(dir, &["--only", "redundant-array-pass", "--fail-on", "p4"]);
    assert_eq!(code(&rescan), 0, "re-scan after --fix must be clean");
}
