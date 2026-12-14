//! The repository at one moment, read from the worktree or from a git tree with two subprocesses.

use crate::history::History;
use crate::markdown;
use crate::model::RepoPath;
use crate::workspace::{self, tsconfig};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;

const CONTROL_FILES: &[&str] = &[".slopzero.toml", ".slopzero.allow"];
const MANIFEST_NAMES: &[&str] = &["package.json", "pnpm-workspace.yaml", ".gitattributes", "index.html"];

#[derive(Clone)]
pub struct Snapshot {
    /// The commit, or `None` for the worktree.
    pub rev: Option<String>,
    /// The directory every path is relative to; `None` for a snapshot built in memory.
    pub root: Option<PathBuf>,
    /// Every file, read or not, outside `node_modules`.
    paths: BTreeSet<RepoPath>,
    /// Sources, Markdown documents, manifests and slopzero's own files.
    texts: BTreeMap<RepoPath, Arc<str>>,
    /// Symlinks to a path inside the repository, by the path they point to.
    links: BTreeMap<RepoPath, RepoPath>,
    /// Files slopzero could not decode as UTF-8.
    pub skipped: Vec<RepoPath>,
    /// Why a `.slopzero.toml` or `.slopzero.allow` that exists could not be read.
    control_errors: BTreeMap<RepoPath, &'static str>,
    pub configs: Arc<tsconfig::Configs>,
    /// The latest commits up to this snapshot.
    pub history: History,
    /// Whether this worktree had uncommitted modifications when the snapshot was read.
    pub dirty_worktree: bool,
}

impl Snapshot {
    /// The files on disk; inside git, those `git ls-files` lists, so a clean worktree holds what `HEAD` does.
    pub fn from_worktree(location: &Location) -> Result<Self, String> {
        let root = &location.root;
        let mut snapshot = Snapshot::empty(None, Some(root.clone()));
        if location.in_git {
            let listing = git_bytes(root, &["ls-files", "-z", "--cached", "--others", "--exclude-standard"])?;
            for path in utf8_entries(&listing) {
                snapshot.read_file(root, RepoPath::new(path))?;
            }
            snapshot.dirty_worktree = git(root, &["--no-optional-locks", "status", "--porcelain", "--untracked-files=normal"])
                .ok()
                .is_some_and(|s| !s.is_empty());
        } else {
            let walk = ignore::WalkBuilder::new(root)
                .hidden(false)
                .filter_entry(|e| !matches!(e.file_name().to_str(), Some(".git" | "node_modules")))
                .build();
            for entry in walk {
                let entry = entry.map_err(|e| format!("failed to walk {}: {e}", root.display()))?;
                if let Some(path) = repo_path(root, entry.path()) {
                    snapshot.read_file(root, path)?;
                }
            }
        }
        snapshot.finish()
    }

    pub fn from_tree(root: &Path, rev: &str) -> Result<Self, String> {
        let mut snapshot = Snapshot::empty(Some(rev.to_string()), Some(root.to_path_buf()));
        let listing = git_bytes(root, &["ls-tree", "-r", "-z", "--full-tree", rev])?;
        let mut blobs = BTreeMap::<&str, Vec<(RepoPath, bool)>>::new();
        for entry in utf8_entries(&listing) {
            let (meta, path) = entry.split_once('\t').ok_or_else(|| format!("unexpected `git ls-tree` line: {entry}"))?;
            let fields: Vec<&str> = meta.split_whitespace().collect();
            let [mode, kind, object] = fields[..] else {
                return Err(format!("unexpected `git ls-tree` line: {entry}"));
            };
            let path = RepoPath::new(path);
            if kind != "blob" || path.as_str().split('/').any(|s| s == "node_modules") {
                continue;
            }
            let link = mode == "120000";
            if !link {
                snapshot.paths.insert(path.clone());
                if !wanted(&path) {
                    continue;
                }
            }
            blobs.entry(object).or_default().push((path, link));
        }
        let objects: Vec<_> = blobs.keys().copied().collect();
        cat_file(root, &objects, |object, bytes| {
            let bytes = bytes.ok_or_else(|| format!("git cat-file cannot find {object}"))?;
            let text = std::str::from_utf8(&bytes).ok().map(Arc::<str>::from);
            for (path, link) in blobs.remove(object).expect("requested blob") {
                match (&text, link) {
                    (Some(text), true) => snapshot.link(path, text),
                    (Some(text), false) => {
                        snapshot.texts.insert(path, text.clone());
                    }
                    (None, false) => snapshot.skip(path, "not UTF-8"),
                    (None, true) => {}
                }
            }
            Ok(())
        })?;
        snapshot.finish()
    }

    fn empty(rev: Option<String>, root: Option<PathBuf>) -> Self {
        Snapshot {
            rev,
            root,
            paths: BTreeSet::new(),
            texts: BTreeMap::new(),
            links: BTreeMap::new(),
            skipped: Vec::new(),
            control_errors: BTreeMap::new(),
            configs: Arc::default(),
            history: History::default(),
            dirty_worktree: false,
        }
    }

    #[doc(hidden)]
    pub fn from_texts(files: &[(&str, &str)]) -> Self {
        let mut snapshot = Snapshot::empty(None, None);
        for (path, text) in files {
            snapshot.paths.insert(RepoPath::new(*path));
            snapshot.insert(RepoPath::new(*path), text.as_bytes().to_vec());
        }
        snapshot.finish().expect("all fixture contents are in memory")
    }

    fn finish(mut self) -> Result<Self, String> {
        self.configs = Arc::new(tsconfig::resolve(&mut self)?);
        self.skipped.sort();
        Ok(self)
    }

    /// Resolve file and directory aliases within this revision, without following a host symlink.
    pub(crate) fn real_path(&self, path: &RepoPath) -> Option<RepoPath> {
        if self.links.is_empty() {
            return Some(path.clone());
        }
        let mut path = path.as_str().to_owned();
        let mut followed = BTreeSet::new();
        loop {
            let ends = path.match_indices('/').map(|(i, _)| i).chain([path.len()]);
            let link = ends.filter_map(|end| self.links.get_key_value(&RepoPath::new(&path[..end]))).next();
            let Some((link, target)) = link else { return Some(RepoPath::new(path)) };
            if !followed.insert(link) {
                return None;
            }
            path = workspace::join(target.as_str(), &path[link.as_str().len()..])?;
        }
    }

    /// A relative base such as `configs/strict.json` need not be named `tsconfig*.json`.
    pub(crate) fn config_text(&mut self, path: &RepoPath) -> Result<Option<&str>, String> {
        if !wanted(path)
            && !self.texts.contains_key(path)
            && self.paths.contains(path)
            && let Some(root) = &self.root
        {
            let bytes = match &self.rev {
                Some(rev) => git_bytes(root, &["cat-file", "blob", &format!("{rev}:{path}")])?,
                None => std::fs::read(root.join(path.as_str())).map_err(|e| format!("failed to read {path}: {e}"))?,
            };
            self.insert(path.clone(), bytes);
        }
        Ok(self.text(path).map(AsRef::as_ref))
    }

    /// Reads a regular file and records a symlink; submodule checkouts and deleted tracked files are skipped.
    fn read_file(&mut self, root: &Path, path: RepoPath) -> Result<(), String> {
        if path.as_str().split('/').any(|s| s == "node_modules") {
            return Ok(());
        }
        let full = root.join(path.as_str());
        let metadata = match std::fs::symlink_metadata(&full) {
            Ok(metadata) => metadata,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(format!("failed to stat {path}: {e}")),
        };
        if metadata.is_symlink() {
            if let Some(target) = std::fs::read_link(&full).ok().as_deref().and_then(Path::to_str) {
                self.link(path, &target.replace('\\', "/"));
            }
            return Ok(());
        }
        if !metadata.is_file() || !self.paths.insert(path.clone()) || !wanted(&path) {
            return Ok(());
        }
        let bytes = std::fs::read(&full).map_err(|e| format!("failed to read {path}: {e}"))?;
        self.insert(path, bytes);
        Ok(())
    }

    fn insert(&mut self, path: RepoPath, bytes: Vec<u8>) {
        match String::from_utf8(bytes) {
            Ok(text) => {
                self.texts.insert(path, text.into());
            }
            Err(_) => self.skip(path, "not UTF-8"),
        }
    }

    /// Records the symlink at `path` to `target`, relative to the link's directory. An absolute
    /// target names a path on one machine; it and a target outside the repository are skipped.
    fn link(&mut self, path: RepoPath, target: &str) {
        if target.starts_with('/') || target.contains(':') {
            return;
        }
        let Some(to) = workspace::join(workspace::parent(path.as_str()), target) else { return };
        if !to.split('/').any(|s| s == "node_modules") {
            self.links.insert(path, RepoPath::new(to));
        }
    }

    /// A control file that cannot be read is an error, not a missing file.
    fn skip(&mut self, path: RepoPath, reason: &'static str) {
        if CONTROL_FILES.contains(&path.as_str()) {
            self.control_errors.insert(path, reason);
        } else {
            self.skipped.push(path);
        }
    }

    /// Why `path`, a `.slopzero.toml` or `.slopzero.allow` that exists, could not be read.
    pub fn control_error(&self, path: &RepoPath) -> Option<&'static str> {
        self.control_errors.get(path).copied()
    }

    /// Overlay checked regular files, preserving the original root, history and symlink targets.
    #[doc(hidden)]
    pub fn with_changes(&self, changes: &BTreeMap<RepoPath, Option<Arc<str>>>) -> Result<Self, String> {
        let mut next = self.clone();
        for (path, text) in changes {
            if let Some(text) = text {
                next.paths.insert(path.clone());
                next.texts.insert(path.clone(), text.clone());
            } else {
                next.paths.remove(path);
                next.texts.remove(path);
            }
        }
        next.skipped.retain(|p| !changes.contains_key(p));
        if changes.keys().any(|p| p.as_str().ends_with(".json")) {
            return next.finish();
        }
        Ok(next)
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

    /// Symlinks inside the repository, by the path they point to; not among `paths`.
    pub fn links(&self) -> &BTreeMap<RepoPath, RepoPath> {
        &self.links
    }
}

fn is_config(name: &str) -> bool {
    (name.starts_with("tsconfig") || name.starts_with("jsconfig")) && name.ends_with(".json")
}

fn is_workflow(path: &RepoPath) -> bool {
    let s = path.as_str();
    s.starts_with(".github/workflows/") && (s.ends_with(".yml") || s.ends_with(".yaml"))
}

fn wanted(path: &RepoPath) -> bool {
    let name = path.file_name();
    workspace::is_source(path)
        || markdown::is_doc(path)
        || CONTROL_FILES.contains(&path.as_str())
        || MANIFEST_NAMES.contains(&name)
        || is_config(name)
        || is_workflow(path)
        || path.as_str().ends_with(".openapi-generator/FILES")
}

fn repo_path(root: &Path, path: &Path) -> Option<RepoPath> {
    let relative = path.strip_prefix(root).ok()?;
    let parts: Option<Vec<&str>> = relative.components().map(|c| c.as_os_str().to_str()).collect();
    Some(RepoPath::new(parts?.join("/")))
}

/// History is optional. A missing object or non-UTF-8 revision has no source facts.
pub fn read_blobs(root: &Path, objects: &[String]) -> BTreeMap<String, String> {
    let mut seen = BTreeSet::new();
    let objects: Vec<_> = objects.iter().map(String::as_str).filter(|object| seen.insert(*object)).collect();
    let mut texts = BTreeMap::new();
    let _ = cat_file(root, &objects, |object, bytes| {
        if let Some(text) = bytes.and_then(|b| String::from_utf8(b).ok()) {
            texts.insert(object.to_string(), text);
        }
        Ok(())
    });
    texts
}

/// Stream one object at a time. A writer thread keeps the pipes from deadlocking.
fn cat_file(root: &Path, objects: &[&str], mut each: impl FnMut(&str, Option<Vec<u8>>) -> Result<(), String>) -> Result<(), String> {
    let mut child = Command::new("git")
        .args(["cat-file", "--batch"])
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("failed to run git cat-file: {e}"))?;
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let request: String = objects.iter().map(|object| format!("{object}\n")).collect();
    let writer = std::thread::spawn(move || stdin.write_all(request.as_bytes()));
    let mut reader = BufReader::new(child.stdout.take().expect("stdout is piped"));
    let mut header = String::new();
    let result = objects.iter().try_for_each(|object| {
        header.clear();
        reader.read_line(&mut header).map_err(|e| format!("git cat-file failed: {e}"))?;
        if header.trim_end().ends_with(" missing") {
            return each(object, None);
        }
        let size: usize = header
            .split_whitespace()
            .nth(2)
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| format!("unexpected `git cat-file` header: {}", header.trim()))?;
        let mut bytes = vec![0; size + 1];
        reader.read_exact(&mut bytes).map_err(|e| format!("git cat-file failed: {e}"))?;
        bytes.pop();
        each(object, Some(bytes))
    });
    drop(reader);
    if result.is_err() {
        let _ = child.kill();
    }
    let written = writer.join().expect("writer thread");
    let status = child.wait().map_err(|e| format!("git cat-file failed: {e}"))?;
    result?;
    written.map_err(|e| format!("git cat-file failed: {e}"))?;
    if !status.success() {
        return Err(format!("git cat-file failed: {status}"));
    }
    Ok(())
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
    let root = PathBuf::from(toplevel.trim_end_matches('\n')).canonicalize().map_err(|e| format!("cannot open the git toplevel: {e}"))?;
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

pub fn git(dir: &Path, args: &[&str]) -> Result<String, String> {
    String::from_utf8(git_bytes(dir, args)?).map_err(|_| format!("git {} printed non-UTF-8 output", args.join(" ")))
}

fn git_bytes(dir: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let out =
        Command::new("git").args(args).current_dir(dir).stderr(Stdio::piped()).output().map_err(|e| format!("failed to run git: {e}"))?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).trim().to_string());
    }
    Ok(out.stdout)
}

/// The entries of a `-z` listing; one whose path is not UTF-8 cannot be a `RepoPath` and is left out.
fn utf8_entries(listing: &[u8]) -> impl Iterator<Item = &str> {
    listing.split(|b| *b == 0).filter(|e| !e.is_empty()).filter_map(|e| std::str::from_utf8(e).ok())
}

#[test]
fn history_reads_the_last_object_after_a_large_batch() {
    let dir = tempfile::TempDir::new().unwrap();
    let root = dir.path();
    git(root, &["init", "-q"]).unwrap();
    let store = |text: &str| {
        std::fs::write(root.join("version.ts"), text).unwrap();
        git(root, &["hash-object", "-w", "version.ts"]).unwrap().trim().to_owned()
    };
    let small = store(&"a".repeat(17_000));
    let large = store(&"b".repeat(2 << 20));
    let last = store("export const last = 1");
    let mut batch = vec![small; 4000];
    batch.extend([large.clone(), "0".repeat(40), last.clone()]);
    let texts = read_blobs(root, &batch);
    assert_eq!(texts[&large].len(), 2 << 20);
    assert_eq!(texts[&last], "export const last = 1");
    assert_eq!(texts.len(), 3);
}

#[cfg(test)]
mod overlay_tests {
    use super::*;

    #[test]
    fn overlays_keep_their_origin_and_recompute_inherited_options() {
        let config = RepoPath::new("tsconfig.json");
        let parent = RepoPath::new("settings/base.json");
        let mut original = Snapshot::from_texts(&[
            ("tsconfig.json", r#"{"extends":"./settings/base"}"#),
            ("settings/base.json", r#"{"compilerOptions":{"strict":true}}"#),
            ("entry.ts", "export const x = 1"),
        ]);
        original.rev = Some("historical".to_owned());
        let next =
            original.with_changes(&BTreeMap::from([(parent.clone(), Some(Arc::from(r#"{"compilerOptions":{"strict":false}}"#)))])).unwrap();
        assert_eq!(next.rev, original.rev);
        assert_eq!(original.configs.options[&config].get("strict"), true);
        assert_eq!(next.configs.options[&config].get("strict"), false);
        let removed = next.with_changes(&BTreeMap::from([(parent, None)])).unwrap();
        assert!(removed.configs.options[&config].incomplete);
        let source = original.with_changes(&BTreeMap::from([(RepoPath::new("entry.ts"), None)])).unwrap();
        assert!(Arc::ptr_eq(&source.configs, &original.configs));
        assert_eq!(source.rev, original.rev);
    }
}
