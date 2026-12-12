//! The latest commits up to a snapshot, read with one `git log`: the only code that knows its format.

use crate::model::RepoPath;
use crate::snapshot::git;
use std::collections::BTreeSet;
use std::path::Path;

const DEPTH: &str = "200";
/// Commits changing more files than this are sweeps.
const BULK: usize = 12;
/// Subject leads of commits that touch files for reasons of their own.
const SWEEPS: &[&str] = &["release", "chore(release)", "bump", "format", "fmt", "prettier", "lint", "v0.", "v1.", "v2."];

/// The latest commits up to a snapshot.
#[derive(Clone, Default)]
pub struct History {
    /// Newest first, without merges.
    pub commits: Vec<Commit>,
    pub state: HistoryState,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum HistoryState {
    /// Outside git, or git reads no history, as in a repository without commits.
    #[default]
    NotGit,
    /// A shallow clone, whose history may end before the window does.
    Shallow,
    Complete,
}

#[derive(Clone)]
pub struct Commit {
    pub sha: String,
    pub subject: String,
    /// Committer time, in seconds since the epoch.
    pub time: i64,
    pub changes: Vec<Change>,
}

#[derive(Clone)]
pub struct Change {
    pub path: RepoPath,
    /// The file's blob after the commit; `None` when the commit deletes it.
    pub blob: Option<String>,
    /// The path the commit renamed it from.
    pub renamed_from: Option<RepoPath>,
}

impl Commit {
    /// The files it changed.
    pub fn paths(&self) -> impl Iterator<Item = &RepoPath> {
        self.changes.iter().map(|c| &c.path)
    }

    /// A release, version bump, formatting or lint commit, or one changing more than `BULK` files:
    /// the files it changes together share no concern.
    pub fn is_sweep(&self) -> bool {
        let subject = self.subject.to_ascii_lowercase();
        self.changes.len() > BULK || SWEEPS.iter().any(|s| subject.starts_with(s))
    }
}

/// The latest commits up to `rev`. In diff mode the commits after `base` are the change under
/// review, which merges as one: they are read as one commit, the newest one's, holding what they
/// changed in all and named by the first.
pub fn load(root: &Path, rev: &str, base: Option<&str>) -> History {
    let format = "--format=%x1e%H%x1f%P%x1f%ct%x1f%s";
    let args = ["log", "-n", DEPTH, "--no-merges", "-M", "--raw", "--no-abbrev", format, rev, "--"];
    let Ok(log) = git(root, &args) else { return History::default() };
    let shallow = git(root, &["rev-parse", "--is-shallow-repository"]).is_ok_and(|out| out.trim() == "true");
    let mut commits: Vec<Commit> = log
        .split('\x1e')
        .filter_map(|entry| {
            let (header, raw) = entry.split_once('\n').unwrap_or((entry, ""));
            let mut fields = header.splitn(4, '\x1f');
            let (sha, parents, time, subject) = (fields.next()?, fields.next()?, fields.next()?, fields.next()?);
            // A shallow clone's oldest commit has no parents, so git shows it adding every file.
            if shallow && parents.is_empty() {
                return None;
            }
            Some(Commit {
                sha: sha.to_string(),
                subject: subject.to_string(),
                time: time.parse().ok()?,
                changes: raw.lines().filter_map(change).collect(),
            })
        })
        .collect();
    let branch = base.map(|base| {
        let listed = git(root, &["log", "--no-merges", "--format=%H%x1f%s", &format!("{base}..{rev}"), "--"]);
        (listed, git(root, &["diff", "--raw", "-M", "--no-abbrev", &format!("{base}...{rev}"), "--"]))
    });
    if let Some((Ok(listed), Ok(changed))) = &branch {
        squash(&mut commits, listed, changed);
    }
    History { commits, state: if shallow { HistoryState::Shallow } else { HistoryState::Complete } }
}

/// Replaces the commits `branch` lists, newest first, by one commit holding the `changed` lines of
/// `git diff --raw`, at the place of the newest.
fn squash(commits: &mut Vec<Commit>, branch: &str, changed: &str) {
    let listed: Vec<(&str, &str)> = branch.lines().filter_map(|line| line.split_once('\x1f')).collect();
    let shas: BTreeSet<&str> = listed.iter().map(|(sha, _)| *sha).collect();
    let Some(at) = commits.iter().position(|c| shas.contains(c.sha.as_str())) else { return };
    let subject = listed.last().map_or("", |(_, s)| s).to_string();
    commits[at] = Commit { subject, changes: changed.lines().filter_map(change).collect(), ..commits[at].clone() };
    let newest = commits[at].sha.clone();
    commits.retain(|c| c.sha == newest || !shas.contains(c.sha.as_str()));
}

/// One `--raw` line: `:100644 100644 <old blob> <new blob> M\t<path>`, or `R086\t<old path>\t<path>`.
fn change(line: &str) -> Option<Change> {
    let (meta, paths) = line.strip_prefix(':')?.split_once('\t')?;
    let fields: Vec<&str> = meta.split_whitespace().collect();
    let [_, _, _, blob, status] = fields[..] else { return None };
    let blob = (!status.starts_with('D')).then(|| blob.to_string());
    let (renamed_from, path) = match paths.split_once('\t') {
        Some((from, to)) if status.starts_with('R') => (Some(RepoPath::new(from)), to),
        Some((_, to)) => (None, to),
        None => (None, paths),
    };
    Some(Change { path: RepoPath::new(path), blob, renamed_from })
}
