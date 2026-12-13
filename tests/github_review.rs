mod support;

use std::fs;
use support::{code, git, repo, slopzero};

const WORKFLOW: &str = ".github/workflows/slopzero.yml";

#[test]
fn setup_writes_the_reviewed_workflow_once_at_the_git_root() {
    let td = repo(&[("src/a.ts", "export const test = true")]);
    let root = td.path();
    let setup = || slopzero(&root.join("src"), &["--init-github"]);
    let first = setup();
    assert_eq!(code(&first), 0, "{}", String::from_utf8_lossy(&first.stderr));
    let path = root.join(WORKFLOW);
    assert_eq!(fs::read_to_string(&path).unwrap(), include_str!("../.github/workflows/slopzero.yml"));
    fs::write(&path, "custom").unwrap();
    assert_eq!(code(&setup()), 2);
    assert_eq!(fs::read_to_string(path).unwrap(), "custom");
}

#[test]
fn github_editor_prefills_the_workflow_on_the_remote_default_branch_without_writing() {
    let td = repo(&[("a.ts", "")]);
    let root = td.path();
    git(root, &["remote", "add", "origin", "git@github.com:example/my-repo.git"]);
    git(root, &["symbolic-ref", "refs/remotes/origin/HEAD", "refs/remotes/origin/trunk"]);
    let link = || slopzero(root, &["--init-github=link"]);
    let out = link();
    assert_eq!(code(&out), 0, "{}", String::from_utf8_lossy(&out.stderr));
    let url = String::from_utf8(out.stdout).unwrap();
    assert!(
        url.starts_with("https://github.com/example/my-repo/new/trunk?filename=.github/workflows/slopzero.yml&value=name%3A%20slopzero%0A")
    );
    assert!(url.contains("ready_for_review"));
    assert!(!root.join(WORKFLOW).exists());
    git(root, &["remote", "set-url", "origin", "https://example.net/private/repo.git"]);
    assert_eq!(code(&link()), 2);
}

#[cfg(unix)]
#[test]
fn do_not_follow_a_workflow_directory_out_of_the_repository() {
    let td = repo(&[("a.ts", "")]);
    let other = tempfile::tempdir().unwrap();
    std::os::unix::fs::symlink(other.path(), td.path().join(".github")).unwrap();
    assert_eq!(code(&slopzero(td.path(), &["--init-github"])), 2);
    assert!(!other.path().join("workflows").exists());
}
