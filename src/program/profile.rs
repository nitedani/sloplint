//! Measurements for a profiling build. A normal build has no timers or counters.

#[derive(Default)]
pub(crate) struct Clock {
    #[cfg(feature = "profiling")]
    sample: enabled::Sample,
}

impl Clock {
    pub fn mark(&mut self, _stage: &'static str) {
        #[cfg(feature = "profiling")]
        self.sample.record(_stage);
    }
}

#[cfg(feature = "profiling")]
pub(crate) use enabled::{BLOCKS, JOINS, REUSED, REVISITS};

#[cfg(feature = "profiling")]
mod enabled {
    use serde_json::json;
    use std::fs;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Instant;

    pub(crate) static BLOCKS: AtomicUsize = AtomicUsize::new(0);
    pub(crate) static REVISITS: AtomicUsize = AtomicUsize::new(0);
    pub(crate) static JOINS: AtomicUsize = AtomicUsize::new(0);
    pub(crate) static REUSED: AtomicUsize = AtomicUsize::new(0);

    pub(super) struct Sample {
        instant: Instant,
        cpu: Option<u64>,
        work: [usize; 4],
    }

    /// The sum of user and system ticks, including all worker threads.
    fn process_ticks() -> Option<u64> {
        let stat = fs::read_to_string("/proc/self/stat").ok()?;
        let mut fields = stat.rsplit_once(')')?.1.split_whitespace().skip(11);
        Some(fields.next()?.parse::<u64>().ok()? + fields.next()?.parse::<u64>().ok()?)
    }

    impl Default for Sample {
        fn default() -> Self {
            Self {
                instant: Instant::now(),
                cpu: process_ticks(),
                work: [&BLOCKS, &REVISITS, &JOINS, &REUSED].map(|count| count.load(Ordering::Relaxed)),
            }
        }
    }

    impl Sample {
        pub(super) fn record(&mut self, stage: &str) {
            let now = Self::default();
            let status = fs::read_to_string("/proc/self/status").unwrap_or_default();
            let kib = |key| status.lines().find_map(|line| line.strip_prefix(key)?.split_whitespace().next()?.parse::<u64>().ok());
            let [blocks, revisits, joins, reused] = std::array::from_fn(|i| now.work[i] - self.work[i]);
            eprintln!(
                "{}",
                json!({
                    "stage": stage, "wall_us": now.instant.duration_since(self.instant).as_micros(),
                    "cpu_ticks": now.cpu.zip(self.cpu).map(|(end, start)| end - start),
                    "rss_kib": kib("VmRSS:"), "peak_kib": kib("VmHWM:"),
                    "blocks": blocks, "revisits": revisits, "joins": joins, "files_reused": reused
                })
            );
            *self = now;
        }
    }
}

/// Keep the baseline alive as a patch judge does, releasing each candidate before the next.
#[cfg(all(test, feature = "profiling"))]
#[test]
fn repeated_judgments() {
    use crate::config::{Filters, Policy};
    use crate::snapshot::{Snapshot, locate};
    use std::collections::BTreeSet;
    use std::path::Path;

    let snapshot = match std::env::var_os("SLOPZERO_PROFILE_ROOT") {
        Some(root) => Snapshot::from_worktree(&locate(Path::new(&root)).unwrap()).unwrap(),
        None => Snapshot::from_texts(&[("src/reader.ts", "export function read(input: string) { return input.length }")]),
    };
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let (base, raw) = super::build(&snapshot, &policy).unwrap();
    let keys = |items: &[crate::finding::Finding]| items.iter().map(|f| f.key().as_str().to_owned()).collect::<Vec<_>>();
    let expected = keys(&raw);
    let mut profile = Clock::default();
    for _ in 0..10 {
        let (candidate, actual) = super::rebuild(&base, &snapshot, &policy, &BTreeSet::new()).unwrap();
        assert_eq!(expected, keys(&actual));
        drop((candidate, actual));
        profile.mark("released");
    }
}
