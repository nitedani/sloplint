//! The subset of the checker filesystem actually observed by each project.
//! Missing files, directory membership and symlink targets matter just as much
//! as source bytes. Reads are interned across groups within one revision.
use super::{SnapshotFs, SourceStamp};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use tsrs_vfs::{Entries, FS, FileInfo};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(usize)]
pub(super) enum Op {
    Source = 0,
    File = 1,
    Directory = 2,
    Children = 3,
    Stat = 4,
    Real = 5,
}

const OP_COUNT: usize = 6;

#[derive(PartialEq, Eq)]
pub(super) enum Answer {
    Source(SourceStamp),
    Exists(bool),
    Children(Entries),
    Stat(Option<FileInfo>),
    Real(String),
}

pub(super) struct Read {
    pub(super) path: String,
    pub(super) op: Op,
    pub(super) answer: Answer,
}

#[derive(Default)]
pub(super) struct Inputs(pub(super) Vec<Arc<Read>>);

#[derive(Default)]
struct Log {
    seen: [HashMap<String, (usize, Arc<Read>)>; OP_COUNT],
    current: Inputs,
    epoch: usize,
}

pub(super) struct Recorder {
    fs: Arc<SnapshotFs>,
    log: Mutex<Log>,
}

enum SeenSource {
    Missing,
    Present,
    Unknown,
}

fn eval_non_source(fs: &SnapshotFs, op: Op, path: &str) -> Answer {
    match op {
        Op::Source => unreachable!("source reads are stamped directly"),
        Op::File => Answer::Exists(fs.file_exists(path)),
        Op::Directory => Answer::Exists(fs.directory_exists(path)),
        Op::Children => Answer::Children(fs.get_accessible_entries(path)),
        Op::Stat => Answer::Stat(fs.stat(path)),
        Op::Real => Answer::Real(fs.realpath(path)),
    }
}

/// Lock-free validation of one saved project's recorded reads directly against `fs`.
pub(super) fn matches_snapshot(fs: &SnapshotFs, inputs: &Inputs) -> bool {
    inputs.0.iter().all(|old| match (old.op, &old.answer) {
        (Op::Source, Answer::Source(expected)) => fs.source_stamp(&old.path, expected) == *expected,
        (op, _) => eval_non_source(fs, op, &old.path) == old.answer,
    })
}

/// Like [`matches_snapshot`], but allows `Op::Source` and `Op::Stat` reads outside `group_paths`
/// whose resolved path is proven to have an identical exported surface (`ignored_sources`) to
/// reuse cached downstream `tsconfig` projects without recompiling them.
pub(super) fn matches_snapshot_ignoring(
    fs: &SnapshotFs,
    inputs: &Inputs,
    ignored_sources: &std::collections::BTreeSet<String>,
    group_paths: &std::collections::BTreeSet<String>,
) -> bool {
    inputs.0.iter().all(|old| match (old.op, &old.answer) {
        (Op::Source, Answer::Source(expected)) => {
            if fs.source_stamp(&old.path, expected) == *expected {
                return true;
            }
            let (resolved, _) = fs.resolve(&old.path);
            !group_paths.contains(resolved.as_ref()) && ignored_sources.contains(resolved.as_ref())
        }
        (Op::Stat, _) => {
            if eval_non_source(fs, Op::Stat, &old.path) == old.answer {
                return true;
            }
            let (resolved, _) = fs.resolve(&old.path);
            !group_paths.contains(resolved.as_ref()) && ignored_sources.contains(resolved.as_ref())
        }
        (op, _) => eval_non_source(fs, op, &old.path) == old.answer,
    })
}

#[cfg(feature = "profiling")]
pub(super) fn first_mismatch(
    fs: &SnapshotFs,
    inputs: &Inputs,
    ignored_sources: Option<&std::collections::BTreeSet<String>>,
    group_paths: &std::collections::BTreeSet<String>,
) -> Option<(&'static str, String)> {
    for old in &inputs.0 {
        let ok = match (old.op, &old.answer) {
            (Op::Source, Answer::Source(expected)) => {
                fs.source_stamp(&old.path, expected) == *expected
                    || ignored_sources.is_some_and(|ig| {
                        let (resolved, _) = fs.resolve(&old.path);
                        !group_paths.contains(resolved.as_ref()) && ig.contains(resolved.as_ref())
                    })
            }
            (Op::Stat, _) => {
                eval_non_source(fs, Op::Stat, &old.path) == old.answer
                    || ignored_sources.is_some_and(|ig| {
                        let (resolved, _) = fs.resolve(&old.path);
                        !group_paths.contains(resolved.as_ref()) && ig.contains(resolved.as_ref())
                    })
            }
            (op, _) => eval_non_source(fs, op, &old.path) == old.answer,
        };
        if !ok {
            let label = match old.op {
                Op::Source => "Source",
                Op::File => "File",
                Op::Directory => "Directory",
                Op::Children => "Children",
                Op::Stat => "Stat",
                Op::Real => "Real",
            };
            return Some((label, old.path.clone()));
        }
    }
    None
}

impl Recorder {
    pub fn new(fs: Arc<SnapshotFs>) -> Self {
        Self { fs, log: Mutex::default() }
    }

    pub fn take(&self) -> Inputs {
        let mut log = self.log.lock().unwrap_or_else(|e| e.into_inner());
        log.epoch += 1;
        std::mem::take(&mut log.current)
    }

    fn read(&self, op: Op, path: &str) -> Arc<Read> {
        {
            let mut log = self.log.lock().unwrap_or_else(|e| e.into_inner());
            let epoch = log.epoch;
            if let Some((last_seen, item)) = log.seen[op as usize].get_mut(path) {
                let read = Arc::clone(item);
                if *last_seen != epoch {
                    *last_seen = epoch;
                    log.current.0.push(Arc::clone(&read));
                }
                return read;
            }
        }
        let answer = eval_non_source(&self.fs, op, path);
        let mut log = self.log.lock().unwrap_or_else(|e| e.into_inner());
        let epoch = log.epoch;
        let (last_seen, item) = log.seen[op as usize]
            .entry(path.to_owned())
            .or_insert_with(|| (usize::MAX, Arc::new(Read { op, path: path.to_owned(), answer })));
        let read = Arc::clone(item);
        if *last_seen != epoch {
            *last_seen = epoch;
            log.current.0.push(Arc::clone(&read));
        }
        read
    }
}

impl FS for Recorder {
    fn use_case_sensitive_file_names(&self) -> bool {
        self.fs.use_case_sensitive_file_names()
    }
    fn file_exists(&self, path: &str) -> bool {
        matches!(self.read(Op::File, path).answer, Answer::Exists(true))
    }
    fn directory_exists(&self, path: &str) -> bool {
        matches!(self.read(Op::Directory, path).answer, Answer::Exists(true))
    }
    fn read_file(&self, path: &str) -> Option<String> {
        let seen = {
            let mut log = self.log.lock().unwrap_or_else(|e| e.into_inner());
            let epoch = log.epoch;
            if let Some((last_seen, item)) = log.seen[Op::Source as usize].get_mut(path) {
                let read = Arc::clone(item);
                let missing = matches!(read.answer, Answer::Source(SourceStamp::Missing));
                if *last_seen != epoch {
                    *last_seen = epoch;
                    log.current.0.push(read);
                }
                if missing { SeenSource::Missing } else { SeenSource::Present }
            } else {
                SeenSource::Unknown
            }
        };
        match seen {
            SeenSource::Missing => return None,
            SeenSource::Present => return self.fs.read_file(path),
            SeenSource::Unknown => {}
        }
        let (text, stamp) = self.fs.read_file_stamped(path);
        let mut log = self.log.lock().unwrap_or_else(|e| e.into_inner());
        let epoch = log.epoch;
        let (last_seen, item) = log.seen[Op::Source as usize]
            .entry(path.to_owned())
            .or_insert_with(|| (usize::MAX, Arc::new(Read { op: Op::Source, path: path.to_owned(), answer: Answer::Source(stamp) })));
        let read = Arc::clone(item);
        if *last_seen != epoch {
            *last_seen = epoch;
            log.current.0.push(read);
        }
        text
    }
    fn get_accessible_entries(&self, path: &str) -> Entries {
        let Answer::Children(answer) = &self.read(Op::Children, path).answer else { unreachable!() };
        answer.clone()
    }
    fn stat(&self, path: &str) -> Option<FileInfo> {
        let Answer::Stat(answer) = &self.read(Op::Stat, path).answer else { unreachable!() };
        answer.clone()
    }
    fn realpath(&self, path: &str) -> String {
        let Answer::Real(answer) = &self.read(Op::Real, path).answer else { unreachable!() };
        answer.clone()
    }
    fn write_file(&self, path: &str, data: &str) -> Result<(), String> {
        self.fs.write_file(path, data)
    }
    fn append_file(&self, path: &str, data: &str) -> Result<(), String> {
        self.fs.append_file(path, data)
    }
    fn remove(&self, path: &str) -> Result<(), String> {
        self.fs.remove(path)
    }
    fn chtimes(&self, path: &str, a: std::time::SystemTime, m: std::time::SystemTime) -> Result<(), String> {
        self.fs.chtimes(path, a, m)
    }
}
