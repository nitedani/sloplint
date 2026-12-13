//! A symlink to a file inside the repository resolves to that file, in the worktree and in a
//! commit's tree alike.
#![cfg(unix)]

mod support;

use std::os::unix::fs::symlink;
use support::{commit, json, repo, rules, write};

const VERSION: &str = "export const PROJECT_VERSION = '0.4.0'\n";
const DOCPRESS: &str = "import { PROJECT_VERSION } from './utils/PROJECT_VERSION'\n\nexport default { version: PROJECT_VERSION }\n";

#[test]
fn each_revision_follows_its_own_config_links() {
    let td = repo(&[
        ("src/version.ts", VERSION),
        ("settings/on.json", r#"{"compilerOptions":{"strict":true}}"#),
        ("settings/off.json", r#"{"compilerOptions":{"strict":true,"strictFunctionTypes":false}}"#),
        ("app.json", r#"{"extends":"./options/base"}"#),
    ]);
    let dir = td.path();
    symlink("app.json", dir.join("tsconfig.json")).unwrap();
    symlink("settings", dir.join("options")).unwrap();
    let base = dir.join("settings/base.json");
    symlink("on.json", &base).unwrap();
    commit(dir, "enable strict functions");
    let check = |range| rules(&json(dir, &["--diff", range, "--only", "strictness-regression"]).1);
    std::fs::remove_file(&base).unwrap();
    symlink("off.json", &base).unwrap();
    assert_eq!(check("HEAD"), ["strictness-regression"]);
    commit(dir, "override the inherited setting");
    std::fs::remove_file(&base).unwrap();
    symlink("on.json", &base).unwrap();
    assert_eq!(check("HEAD~1..HEAD"), ["strictness-regression"]);
    assert!(check("HEAD~1").is_empty());
}

#[test]
fn an_import_through_an_in_repo_symlink_resolves() {
    let td = repo(&[("packages/vike/src/utils/PROJECT_VERSION.ts", VERSION)]);
    let dir = td.path();
    std::fs::create_dir_all(dir.join("docs/utils")).unwrap();
    symlink("../../packages/vike/src/utils/PROJECT_VERSION.ts", dir.join("docs/utils/PROJECT_VERSION.ts")).unwrap();
    write(dir, "docs/+docpress.tsx", DOCPRESS);
    let unresolved = |args: &[&str]| rules(&json(dir, &[args, &["--only", "unresolved-import"]].concat()).1);
    assert_eq!(unresolved(&[]), Vec::<String>::new(), "the worktree");
    commit(dir, "docs");
    assert_eq!(unresolved(&["--diff", "main..HEAD"]), Vec::<String>::new(), "the commit's tree");

    symlink("b.ts", dir.join("docs/a.ts")).unwrap();
    symlink("a.ts", dir.join("docs/b.ts")).unwrap();
    write(dir, "docs/loop.ts", "import { x } from './a'\n\nexport const y = x\n");
    assert_eq!(unresolved(&[]), ["unresolved-import"], "links that go round in a loop lead nowhere");
}
