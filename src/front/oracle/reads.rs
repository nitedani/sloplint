//! The subset of the checker filesystem actually observed by each project.
//! Missing files, directory membership and symlink targets matter just as much
//! as source bytes. Reads are interned across groups within one revision.
use super::SnapshotFs;
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use tsrs_vfs::{Entries, FS, FileInfo};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Op {
    Source,
    File,
    Directory,
    Children,
    Stat,
    Real,
}

#[derive(PartialEq, Eq)]
enum Answer {
    Source(Option<String>),
    Exists(bool),
    Children(Entries),
    Stat(Option<FileInfo>),
    Real(String),
}

struct Read {
    path: String,
    op: Op,
    answer: Answer,
}

#[derive(Default)]
pub(super) struct Inputs(Vec<Arc<Read>>);

#[derive(Default)]
struct Log {
    seen: HashMap<(Op, String), (usize, Arc<Read>)>,
    current: Inputs,
    epoch: usize,
}

pub(super) struct Recorder {
    fs: SnapshotFs,
    log: Mutex<Log>,
}

impl Recorder {
    pub fn new(fs: SnapshotFs) -> Self {
        Self { fs, log: Mutex::default() }
    }

    pub fn take(&self) -> Inputs {
        let mut log = self.log.lock().unwrap();
        log.epoch += 1;
        std::mem::take(&mut log.current)
    }

    /// Validation reads must not become dependencies of another project.
    pub fn matches(&self, inputs: &Inputs) -> bool {
        let same = inputs.0.iter().all(|old| self.read(old.op, &old.path).answer == old.answer);
        self.take();
        same
    }

    fn read(&self, op: Op, path: &str) -> Arc<Read> {
        let key = (op, path.to_owned());
        let mut log = self.log.lock().unwrap();
        if !log.seen.contains_key(&key) {
            drop(log);
            let answer = match op {
                Op::Source => Answer::Source(self.fs.read_file(path)),
                Op::File => Answer::Exists(self.fs.file_exists(path)),
                Op::Directory => Answer::Exists(self.fs.directory_exists(path)),
                Op::Children => Answer::Children(self.fs.get_accessible_entries(path)),
                Op::Stat => Answer::Stat(self.fs.stat(path)),
                Op::Real => Answer::Real(self.fs.realpath(path)),
            };
            log = self.log.lock().unwrap();
            let read = Arc::new(Read { op, path: path.to_owned(), answer });
            log.seen.entry(key.clone()).or_insert((usize::MAX, read));
        }
        let epoch = log.epoch;
        let (last_seen, item) = log.seen.get_mut(&key).expect("recorded read");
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
        let Answer::Source(answer) = &self.read(Op::Source, path).answer else { unreachable!() };
        answer.clone()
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
