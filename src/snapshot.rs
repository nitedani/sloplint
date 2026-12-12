//! The repository at one moment, read from the worktree or from a git tree with two subprocesses.

use crate::model::RepoPath;
use crate::workspace;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;

const MAX_FILE_BYTES: u64 = 1 << 20;
const CONTROL_FILES: &[&str] = &[".zeroslop.toml", ".zeroslop.allow"];
const MANIFEST_NAMES: &[&str] = &["package.json", "pnpm-workspace.yaml", ".gitattributes", "index.html"];

#[derive(Clone)]
pub struct Snapshot {
    /// The commit, or `None` for the worktree.
    pub rev: Option<String>,
    /// Every file, read or not, outside `node_modules`.
    paths: BTreeSet<RepoPath>,
    /// Sources, manifests and zeroslop's own files.
    texts: BTreeMap<RepoPath, Arc<str>>,
    /// Files zeroslop would read but did not: over 1 MB, or not UTF-8.
    pub skipped: Vec<RepoPath>,
    /// The latest commits up to this snapshot, newest first; empty outside git.
    pub history: Vec<Commit>,
}

/// A commit, without merges.
#[derive(Clone)]
pub struct Commit {
    pub sha: String,
    pub subject: String,
    /// The files it changed.
    pub paths: Vec<RepoPath>,
    /// Part of the change under review in diff mode.
    pub branch: bool,
    /// The paths its `Unit-spec: <path> — <why>` trailers name.
    pub unit_specs: Vec<String>,
}

impl Snapshot {
    pub fn from_worktree(root: &Path) -> Result<Self, String> {
        let mut snapshot = Snapshot::empty(None);
        let walk = ignore::WalkBuilder::new(root)
            .hidden(false)
            .filter_entry(|e| !matches!(e.file_name().to_str(), Some(".git" | "node_modules")))
            .build();
        for entry in walk {
            let entry = entry.map_err(|e| format!("failed to walk {}: {e}", root.display()))?;
            if !entry.file_type().is_some_and(|t| t.is_file()) {
                continue;
            }
            let Some(path) = repo_path(root, entry.path()) else { continue };
            snapshot.paths.insert(path.clone());
            if !wanted(&path) {
                continue;
            }
            let len = entry.metadata().map_err(|e| format!("failed to stat {path}: {e}"))?.len();
            if len > MAX_FILE_BYTES {
                snapshot.skipped.push(path);
                continue;
            }
            let bytes = std::fs::read(entry.path()).map_err(|e| format!("failed to read {path}: {e}"))?;
            snapshot.insert(path, bytes);
        }
        snapshot.skipped.sort();
        Ok(snapshot)
    }

    pub fn from_tree(root: &Path, rev: &str) -> Result<Self, String> {
        let mut snapshot = Snapshot::empty(Some(rev.to_string()));
        let listing = git(root, &["ls-tree", "-r", "-z", "-l", "--full-tree", rev])?;
        let mut blobs = Vec::new();
        for entry in listing.split('\0').filter(|e| !e.is_empty()) {
            let (meta, path) = entry.split_once('\t').ok_or_else(|| format!("unexpected `git ls-tree` line: {entry}"))?;
            let fields: Vec<&str> = meta.split_whitespace().collect();
            let [mode, kind, object, size] = fields[..] else {
                return Err(format!("unexpected `git ls-tree` line: {entry}"));
            };
            let path = RepoPath::new(path);
            if kind != "blob" || mode == "120000" || path.as_str().split('/').any(|s| s == "node_modules") {
                continue;
            }
            snapshot.paths.insert(path.clone());
            if !wanted(&path) {
                continue;
            }
            if size.parse::<u64>().map_or(true, |n| n > MAX_FILE_BYTES) {
                snapshot.skipped.push(path);
                continue;
            }
            blobs.push((path, object.to_string()));
        }
        for ((path, _), bytes) in blobs.iter().zip(cat_blobs(root, &blobs)?) {
            snapshot.insert(path.clone(), bytes);
        }
        snapshot.skipped.sort();
        Ok(snapshot)
    }

    fn empty(rev: Option<String>) -> Self {
        Snapshot { rev, paths: BTreeSet::new(), texts: BTreeMap::new(), skipped: Vec::new(), history: Vec::new() }
    }

    #[cfg(test)]
    pub fn from_texts(files: &[(&str, &str)]) -> Self {
        let mut snapshot = Snapshot::empty(None);
        for (path, text) in files {
            snapshot.paths.insert(RepoPath::new(*path));
            snapshot.insert(RepoPath::new(*path), text.as_bytes().to_vec());
        }
        snapshot
    }

    fn insert(&mut self, path: RepoPath, bytes: Vec<u8>) {
        match String::from_utf8(bytes) {
            Ok(text) => {
                self.texts.insert(path, text.into());
            }
            Err(_) => self.skipped.push(path),
        }
    }

    pub fn text(&self, path: &RepoPath) -> Option<&Arc<str>> {
        self.texts.get(path)
    }

    pub fn texts(&self) -> impl Iterator<Item = (&RepoPath, &Arc<str>)> {
        self.texts.iter()
    }

    pub fn paths(&self) -> &BTreeSet<RepoPath> {
        &self.paths
    }
}

const HISTORY_DEPTH: &str = "200";

/// The latest commits up to `rev` in one `git log`, those after `base` marked as the branch's.
/// Empty when git cannot read a history, as in a repository without commits.
pub fn history(root: &Path, rev: &str, base: Option<&str>) -> Vec<Commit> {
    let format = "--format=%x1e%H%x1f%s%x1f%(trailers:key=Unit-spec,valueonly,separator=%x1d)";
    let args = ["log", "-n", HISTORY_DEPTH, "--no-merges", "--no-renames", "--numstat", format, rev, "--"];
    let Ok(log) = git(root, &args) else { return Vec::new() };
    let branch = base.map(|base| git(root, &["log", "--no-merges", "--format=%H", &format!("{base}..{rev}"), "--"]));
    let branch: BTreeSet<&str> = branch.as_ref().and_then(|b| b.as_deref().ok()).unwrap_or("").lines().collect();
    log.split('\x1e')
        .filter_map(|entry| {
            let (header, numstat) = entry.split_once('\n').unwrap_or((entry, ""));
            let mut fields = header.split('\x1f');
            let (sha, subject, trailers) = (fields.next()?, fields.next()?, fields.next().unwrap_or(""));
            Some(Commit {
                sha: sha.to_string(),
                subject: subject.to_string(),
                paths: numstat.lines().filter_map(|l| l.splitn(3, '\t').nth(2)).map(RepoPath::new).collect(),
                branch: branch.contains(sha),
                unit_specs: trailers.split('\x1d').filter_map(|t| t.split_whitespace().next()).map(String::from).collect(),
            })
        })
        .collect()
}

fn wanted(path: &RepoPath) -> bool {
    let name = path.file_name();
    workspace::is_source(path)
        || CONTROL_FILES.contains(&path.as_str())
        || MANIFEST_NAMES.contains(&name)
        || (name.starts_with("tsconfig") || name.starts_with("jsconfig")) && name.ends_with(".json")
        || path.as_str().ends_with(".openapi-generator/FILES")
}

fn repo_path(root: &Path, path: &Path) -> Option<RepoPath> {
    let relative = path.strip_prefix(root).ok()?;
    let parts: Option<Vec<&str>> = relative.components().map(|c| c.as_os_str().to_str()).collect();
    Some(RepoPath::new(parts?.join("/")))
}

/// Reads blobs in one `git cat-file --batch`; a writer thread keeps the pipes from deadlocking.
fn cat_blobs(root: &Path, blobs: &[(RepoPath, String)]) -> Result<Vec<Vec<u8>>, String> {
    let mut child = Command::new("git")
        .args(["cat-file", "--batch"])
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to run git cat-file: {e}"))?;
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let request: String = blobs.iter().map(|(_, object)| format!("{object}\n")).collect();
    let writer = std::thread::spawn(move || stdin.write_all(request.as_bytes()));
    let mut reader = BufReader::new(child.stdout.take().expect("stdout is piped"));
    let mut out = Vec::with_capacity(blobs.len());
    let mut header = String::new();
    for _ in blobs {
        header.clear();
        reader.read_line(&mut header).map_err(|e| format!("git cat-file failed: {e}"))?;
        let size: usize = header
            .split_whitespace()
            .nth(2)
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| format!("unexpected `git cat-file` header: {}", header.trim()))?;
        let mut bytes = vec![0; size + 1];
        reader.read_exact(&mut bytes).map_err(|e| format!("git cat-file failed: {e}"))?;
        bytes.pop();
        out.push(bytes);
    }
    writer.join().expect("writer thread").map_err(|e| format!("git cat-file failed: {e}"))?;
    child.wait().map_err(|e| format!("git cat-file failed: {e}"))?;
    Ok(out)
}

/// Where a scan path sits: the root every `RepoPath` is relative to, and the scan path under it.
pub struct Location {
    pub root: PathBuf,
    /// The scan path relative to `root`, `""` when they are the same.
    pub prefix: String,
    pub in_git: bool,
}

pub fn locate(scan: &Path) -> Result<Location, String> {
    let scan = scan.canonicalize().map_err(|e| format!("cannot open {}: {e}", scan.display()))?;
    if !scan.is_dir() {
        return Err(format!("{} is not a directory", scan.display()));
    }
    let Ok(toplevel) = git(&scan, &["rev-parse", "--show-toplevel"]) else {
        return Ok(Location { root: scan, prefix: String::new(), in_git: false });
    };
    let root = PathBuf::from(toplevel.trim_end_matches('\n'))
        .canonicalize()
        .map_err(|e| format!("cannot open the git toplevel: {e}"))?;
    let prefix = repo_path(&root, &scan).ok_or_else(|| format!("{} is outside its git toplevel", scan.display()))?;
    Ok(Location { root, prefix: prefix.as_str().to_string(), in_git: true })
}

/// The base commit and, unless the head is the worktree, the head commit of a `--diff` spec:
/// `A` is merge-base(A, HEAD) against the worktree, `A..B` is A against B, `A...B` is
/// merge-base(A, B) against B. An empty side means `HEAD`, as in git.
pub fn revisions(root: &Path, spec: &str) -> Result<(String, Option<String>), String> {
    let side = |rev: &str| commit(root, if rev.is_empty() { "HEAD" } else { rev });
    if let Some((a, b)) = spec.split_once("...") {
        let head = side(b)?;
        Ok((merge_base(root, &side(a)?, &head)?, Some(head)))
    } else if let Some((a, b)) = spec.split_once("..") {
        Ok((side(a)?, Some(side(b)?)))
    } else {
        Ok((merge_base(root, &side(spec)?, &side("HEAD")?)?, None))
    }
}

fn commit(root: &Path, rev: &str) -> Result<String, String> {
    git(root, &["rev-parse", "--verify", "--quiet", "--end-of-options", &format!("{rev}^{{commit}}")])
        .map(|s| s.trim().to_string())
        .map_err(|_| format!("unknown revision `{rev}`"))
}

fn merge_base(root: &Path, a: &str, b: &str) -> Result<String, String> {
    git(root, &["merge-base", a, b]).map(|s| s.trim().to_string()).map_err(|e| format!("no merge base of {a} and {b}: {e}"))
}

fn git(dir: &Path, args: &[&str]) -> Result<String, String> {
    let out = Command::new("git")
        .args(args)
        .current_dir(dir)
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| format!("failed to run git: {e}"))?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).trim().to_string());
    }
    String::from_utf8(out.stdout).map_err(|_| format!("git {} printed non-UTF-8 output", args.join(" ")))
}
