//! The subset of the checker filesystem actually observed by each project.
//! Missing files, directory membership and symlink targets matter just as much
//! as source bytes. Reads are interned across groups within one revision.
use super::{SnapshotFs, SourceStamp};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use tsrs_vfs::{Entries, FS, FileInfo};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(usize)]
enum Op {
    Source = 0,
    File = 1,
    Directory = 2,
    Children = 3,
    Stat = 4,
    Real = 5,
}

const OP_COUNT: usize = 6;

#[derive(PartialEq, Eq)]
enum Answer {
    Source(SourceStamp),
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
    seen: [HashMap<String, (usize, Arc<Read>)>; OP_COUNT],
    current: Inputs,
    epoch: usize,
}

pub(super) struct Recorder {
    fs: SnapshotFs,
    log: Mutex<Log>,
}

enum SeenSource {
    Missing,
    Present,
    Unknown,
}

impl Recorder {
    pub fn new(fs: SnapshotFs) -> Self {
        Self { fs, log: Mutex::default() }
    }

    pub fn take(&self) -> Inputs {
        let mut log = self.log.lock().unwrap_or_else(|e| e.into_inner());
        log.epoch += 1;
        std::mem::take(&mut log.current)
    }

    /// Validation reads must not become dependencies of another project.
    pub fn matches(&self, inputs: &Inputs) -> bool {
        inputs.0.iter().all(|old| self.matches_read(old))
    }

    fn matches_read(&self, old: &Read) -> bool {
        {
            let log = self.log.lock().unwrap_or_else(|e| e.into_inner());
            if let Some((_, cached)) = log.seen[old.op as usize].get(&old.path) {
                return cached.answer == old.answer;
            }
        }
        let answer = match (old.op, &old.answer) {
            (Op::Source, Answer::Source(expected)) => Answer::Source(self.fs.source_stamp(&old.path, expected)),
            (op, _) => self.eval_non_source(op, &old.path),
        };
        let same = answer == old.answer;
        let mut log = self.log.lock().unwrap_or_else(|e| e.into_inner());
        log.seen[old.op as usize]
            .entry(old.path.clone())
            .or_insert_with(|| (usize::MAX, Arc::new(Read { op: old.op, path: old.path.clone(), answer })));
        same
    }

    fn eval_non_source(&self, op: Op, path: &str) -> Answer {
        match op {
            Op::Source => unreachable!("source reads are stamped directly"),
            Op::File => Answer::Exists(self.fs.file_exists(path)),
            Op::Directory => Answer::Exists(self.fs.directory_exists(path)),
            Op::Children => Answer::Children(self.fs.get_accessible_entries(path)),
            Op::Stat => Answer::Stat(self.fs.stat(path)),
            Op::Real => Answer::Real(self.fs.realpath(path)),
        }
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
        let answer = self.eval_non_source(op, path);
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
