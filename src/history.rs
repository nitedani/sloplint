//! The latest commits up to a snapshot, read with one `git log`: the only code that knows its format.

use crate::model::RepoPath;
use crate::snapshot::git;
use std::collections::BTreeSet;
use std::path::Path;

const DEPTH: &str = "200";

/// The latest commits up to a snapshot.
#[derive(Clone, Default)]
pub struct History {
    /// Newest first, without merges.
    pub commits: Vec<Commit>,
    #[allow(dead_code, reason = "the v2 history line reads it")]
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
    #[allow(dead_code, reason = "the v2 history rules read it")]
    pub time: i64,
    pub changes: Vec<Change>,
    /// Part of the change under review in diff mode.
    pub branch: bool,
}

#[allow(dead_code, reason = "the v2 history pass reads it")]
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
}

/// The latest commits up to `rev`, those after `base` marked as the branch's.
pub fn load(root: &Path, rev: &str, base: Option<&str>) -> History {
    let format = "--format=%x1e%H%x1f%ct%x1f%s";
    let args = ["log", "-n", DEPTH, "--no-merges", "--no-renames", "--raw", "--no-abbrev", format, rev, "--"];
    let Ok(log) = git(root, &args) else { return History::default() };
    let branch = base.map(|base| git(root, &["log", "--no-merges", "--format=%H", &format!("{base}..{rev}"), "--"]));
    let branch: BTreeSet<&str> = branch.as_ref().and_then(|b| b.as_deref().ok()).unwrap_or("").lines().collect();
    let commits = log
        .split('\x1e')
        .filter_map(|entry| {
            let (header, raw) = entry.split_once('\n').unwrap_or((entry, ""));
            let mut fields = header.splitn(3, '\x1f');
            let (sha, time, subject) = (fields.next()?, fields.next()?, fields.next()?);
            Some(Commit {
                sha: sha.to_string(),
                subject: subject.to_string(),
                time: time.parse().ok()?,
                changes: raw.lines().filter_map(change).collect(),
                branch: branch.contains(sha),
            })
        })
        .collect();
    let shallow = git(root, &["rev-parse", "--is-shallow-repository"]).is_ok_and(|out| out.trim() == "true");
    History { commits, state: if shallow { HistoryState::Shallow } else { HistoryState::Complete } }
}

/// One `--raw` line: `:100644 100644 <old blob> <new blob> M\t<path>`.
fn change(line: &str) -> Option<Change> {
    let (meta, path) = line.strip_prefix(':')?.split_once('\t')?;
    let fields: Vec<&str> = meta.split_whitespace().collect();
    let [_, _, _, blob, status] = fields[..] else { return None };
    let blob = (!status.starts_with('D')).then(|| blob.to_string());
    Some(Change { path: RepoPath::new(path), blob, renamed_from: None })
}
