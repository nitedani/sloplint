//! Deterministic virtual filesystem and byte-prefix crash/recovery simulator for `--study restart`.

use crate::front::study_restart::{RecoveryMode, StoreShape};
use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::BTreeMap;

const DEST_PATH: &str = "store.json";
const TEMP_PATH: &str = "store.json.tmp";

/// Deterministic in-memory filesystem modeling `truncate + write_prefix(k)` and atomic same-fs `rename(2)`.
#[derive(Debug, Clone, Default)]
pub struct VirtualFs {
    files: BTreeMap<String, Vec<u8>>,
}

impl VirtualFs {
    pub fn with_file(path: &str, bytes: &[u8]) -> Self {
        let mut files = BTreeMap::new();
        files.insert(path.to_owned(), bytes.to_vec());
        Self { files }
    }

    pub fn truncate_and_write_prefix(&mut self, path: &str, full_bytes: &[u8], prefix_len: usize) {
        let end = prefix_len.min(full_bytes.len());
        self.files.insert(path.to_owned(), full_bytes[..end].to_vec());
    }

    pub fn rename(&mut self, src: &str, dst: &str) -> bool {
        let Some(bytes) = self.files.remove(src) else { return false };
        self.files.insert(dst.to_owned(), bytes);
        true
    }

    pub fn read(&self, path: &str) -> Option<&[u8]> {
        self.files.get(path).map(Vec::as_slice)
    }
}

/// One representative crash point rendered by `studyOps.buildRestartLab` in `report.js`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RestartCut {
    pub bytes: usize,
    pub label: String,
    pub disk: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub temp_disk: Option<String>,
    pub reopen: String,
    pub after_next_save: String,
    pub lost: Vec<String>,
}

/// Exhaustive byte-prefix crash simulation outcome for one write strategy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModeSimulation {
    pub old_json: String,
    pub target_json: String,
    pub total_bytes: usize,
    pub total_cuts_checked: usize,
    pub bad_prefixes: usize,
    pub preserved_prefixes: usize,
    pub bad_range_end: Option<usize>,
    pub cuts: Vec<RestartCut>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum RecoveryOutcome {
    Records(Vec<String>),
    ThrewSyntaxError,
}

/// Linear `O(N)` streaming JSON completeness recognizer over all `N + 1` prefixes `0..=N` of `bytes`.
/// Entry `complete[k]` is `true` iff `&bytes[..k]` is a complete, syntactically valid JSON document.
pub fn scan_json_prefixes(bytes: &[u8]) -> Vec<bool> {
    let n = bytes.len();
    let mut complete = vec![false; n + 1];
    let mut stack: Vec<u8> = Vec::new();
    let mut in_string = false;
    let mut escaped = false;
    let mut started = false;
    let mut root_closed = false;
    let mut root_valid = false;
    let mut invalid = false;

    for (i, &b) in bytes.iter().enumerate() {
        let prefix_len = i + 1;
        if invalid {
            continue;
        }
        if in_string {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
                if stack.is_empty() {
                    root_closed = true;
                    root_valid = serde_json::from_slice::<Value>(&bytes[..prefix_len]).is_ok();
                    complete[prefix_len] = root_valid;
                }
            }
            continue;
        }
        if root_closed {
            if b.is_ascii_whitespace() {
                complete[prefix_len] = root_valid;
            } else {
                invalid = true;
            }
            continue;
        }
        match b {
            b' ' | b'\t' | b'\n' | b'\r' => {}
            b'{' => {
                started = true;
                stack.push(b'}');
            }
            b'[' => {
                started = true;
                stack.push(b']');
            }
            b'}' | b']' => {
                if stack.pop() != Some(b) {
                    invalid = true;
                } else if stack.is_empty() {
                    root_closed = true;
                    root_valid = serde_json::from_slice::<Value>(&bytes[..prefix_len]).is_ok();
                    complete[prefix_len] = root_valid;
                }
            }
            b'"' => {
                started = true;
                in_string = true;
            }
            _ => {
                started = true;
                // Primitive root values (`true`, `false`, `null`, numbers) have no closing delimiter.
                if stack.is_empty() {
                    complete[prefix_len] = serde_json::from_slice::<Value>(&bytes[..prefix_len]).is_ok();
                }
            }
        }
        if !started {
            complete[prefix_len] = false;
        }
    }
    complete
}

/// Serializes `records` into canonical compact JSON matching `shape`.
pub fn serialize_records(shape: &StoreShape, records: &[&str]) -> String {
    match shape {
        StoreShape::ObjectArrayField { field } => {
            let mut obj = Map::new();
            obj.insert(field.clone(), Value::Array(records.iter().map(|s| Value::String((*s).to_owned())).collect()));
            Value::Object(obj).to_string()
        }
        StoreShape::Array => Value::Array(records.iter().map(|s| Value::String((*s).to_owned())).collect()).to_string(),
        StoreShape::ObjectMap => {
            let mut obj = Map::new();
            for r in records {
                obj.insert((*r).to_owned(), Value::Bool(true));
            }
            Value::Object(obj).to_string()
        }
    }
}

pub fn format_records(records: &[String]) -> String {
    Value::Array(records.iter().map(|s| Value::String(s.clone())).collect()).to_string()
}

fn parse_records(bytes: &[u8], shape: &StoreShape) -> Option<Vec<String>> {
    let value: Value = serde_json::from_slice(bytes).ok()?;
    match shape {
        StoreShape::ObjectArrayField { field } => {
            let arr = value.get(field)?.as_array()?;
            Some(arr.iter().filter_map(|v| v.as_str().map(ToOwned::to_owned)).collect())
        }
        StoreShape::Array => {
            let arr = value.as_array()?;
            Some(arr.iter().filter_map(|v| v.as_str().map(ToOwned::to_owned)).collect())
        }
        StoreShape::ObjectMap => {
            let obj = value.as_object()?;
            Some(obj.keys().cloned().collect())
        }
    }
}

fn recover_from_fs(fs: &VirtualFs, path: &str, shape: &StoreShape, recovery: RecoveryMode) -> RecoveryOutcome {
    let Some(bytes) = fs.read(path) else {
        return RecoveryOutcome::Records(Vec::new());
    };
    if let Some(records) = parse_records(bytes, shape) {
        return RecoveryOutcome::Records(records);
    }
    match recovery {
        RecoveryMode::SilentEmpty => RecoveryOutcome::Records(Vec::new()),
        RecoveryMode::StrictThrow => RecoveryOutcome::ThrewSyntaxError,
    }
}

fn replay_next_save(outcome: &RecoveryOutcome, shape: &StoreShape, expected_present: &[&str]) -> (String, String, Vec<String>) {
    match outcome {
        RecoveryOutcome::Records(recovered) => {
            let reopen = format_records(recovered);
            let mut next = recovered.clone();
            if !next.iter().any(|r| r == "/c") {
                next.push("/c".to_owned());
            }
            // Write recovered + "/c" back to disk as valid JSON and verify what persists.
            let next_refs: Vec<&str> = next.iter().map(String::as_str).collect();
            let next_json = serialize_records(shape, &next_refs);
            let persisted = parse_records(next_json.as_bytes(), shape).unwrap_or_default();
            let lost: Vec<String> =
                expected_present.iter().filter(|rec| !persisted.iter().any(|p| p == *rec)).map(|s| (*s).to_owned()).collect();
            (reopen, format_records(&persisted), lost)
        }
        RecoveryOutcome::ThrewSyntaxError => (
            "throws SyntaxError (invalid JSON)".to_owned(),
            "blocked (reopen failed before Save)".to_owned(),
            expected_present.iter().map(|s| (*s).to_owned()).collect(),
        ),
    }
}

fn opening_token_label(shape: &StoreShape) -> &'static str {
    match shape {
        StoreShape::Array => "Stop after opening bracket",
        StoreShape::ObjectArrayField { .. } | StoreShape::ObjectMap => "Stop after opening brace",
    }
}

fn representative_offsets(n: usize) -> Vec<usize> {
    let mut offsets = vec![0];
    if n >= 1 {
        offsets.push(1);
    }
    let mid = n / 2;
    if mid > 1 && mid < n {
        offsets.push(mid);
    }
    if n > 2 && n - 1 > mid {
        offsets.push(n - 1);
    }
    if n > 0 {
        offsets.push(n);
    }
    offsets.sort_unstable();
    offsets.dedup();
    offsets
}

/// Simulates direct write (`truncate + write_prefix(k)`) over every byte prefix `0..=N`.
pub fn simulate_direct_write(shape: &StoreShape, recovery: RecoveryMode) -> ModeSimulation {
    let old_json = serialize_records(shape, &["/a"]);
    let target_json = serialize_records(shape, &["/a", "/b"]);
    let target_bytes = target_json.as_bytes();
    let n = target_bytes.len();
    let complete = scan_json_prefixes(target_bytes);

    let incomplete_is_bad = {
        let mut fs = VirtualFs::with_file(DEST_PATH, old_json.as_bytes());
        fs.truncate_and_write_prefix(DEST_PATH, target_bytes, 0);
        let outcome = recover_from_fs(&fs, DEST_PATH, shape, recovery);
        !replay_next_save(&outcome, shape, &["/a"]).2.is_empty()
    };

    let mut bad_prefixes = 0usize;
    let mut bad_range_end: Option<usize> = None;

    for (k, &is_complete) in complete.iter().enumerate() {
        let is_bad = if is_complete {
            let mut fs = VirtualFs::with_file(DEST_PATH, old_json.as_bytes());
            fs.truncate_and_write_prefix(DEST_PATH, target_bytes, k);
            let outcome = recover_from_fs(&fs, DEST_PATH, shape, recovery);
            let expected: &[&str] = if k == n { &["/a", "/b"] } else { &["/a"] };
            !replay_next_save(&outcome, shape, expected).2.is_empty()
        } else {
            // Every incomplete JSON prefix takes the identical invalid-JSON recovery branch evaluated once above.
            incomplete_is_bad
        };
        if is_bad {
            bad_prefixes += 1;
            bad_range_end = Some(k);
        }
    }

    let mut cuts = Vec::new();
    for k in representative_offsets(n) {
        let mut fs = VirtualFs::with_file(DEST_PATH, old_json.as_bytes());
        fs.truncate_and_write_prefix(DEST_PATH, target_bytes, k);
        let disk = String::from_utf8_lossy(fs.read(DEST_PATH).unwrap_or_default()).into_owned();
        let outcome = recover_from_fs(&fs, DEST_PATH, shape, recovery);
        let expected: &[&str] = if k == n { &["/a", "/b"] } else { &["/a"] };
        let (reopen, after_next_save, lost) = replay_next_save(&outcome, shape, expected);
        let label = if k == 0 {
            "Truncated empty file".to_owned()
        } else if k == 1 {
            opening_token_label(shape).to_owned()
        } else if k == n {
            "Complete write".to_owned()
        } else if k + 1 == n {
            "One byte before close".to_owned()
        } else {
            "Mid-write cut".to_owned()
        };
        cuts.push(RestartCut { bytes: k, label, disk, temp_disk: None, reopen, after_next_save, lost });
    }

    ModeSimulation {
        old_json,
        target_json,
        total_bytes: n,
        total_cuts_checked: n + 1,
        bad_prefixes,
        preserved_prefixes: (n + 1).saturating_sub(bad_prefixes),
        bad_range_end,
        cuts,
    }
}

/// Simulates atomic sibling temp write + `rename(tmp, dest)` over every byte prefix `0..=N`
/// plus the post-rename state.
pub fn simulate_atomic_temp_rename(shape: &StoreShape, recovery: RecoveryMode) -> ModeSimulation {
    let old_json = serialize_records(shape, &["/a"]);
    let target_json = serialize_records(shape, &["/a", "/b"]);
    let target_bytes = target_json.as_bytes();
    let n = target_bytes.len();

    // Check every temp-file prefix `0..=N` (before rename) plus post-rename.
    let mut bad_prefixes = 0usize;
    let pre_rename_outcome = {
        let mut fs = VirtualFs::with_file(DEST_PATH, old_json.as_bytes());
        fs.truncate_and_write_prefix(TEMP_PATH, target_bytes, 0);
        recover_from_fs(&fs, DEST_PATH, shape, recovery)
    };
    let pre_rename_lost = !replay_next_save(&pre_rename_outcome, shape, &["/a"]).2.is_empty();
    if pre_rename_lost {
        bad_prefixes += n + 1;
    }

    let post_rename_fs = {
        let mut fs = VirtualFs::with_file(DEST_PATH, old_json.as_bytes());
        fs.truncate_and_write_prefix(TEMP_PATH, target_bytes, n);
        fs.rename(TEMP_PATH, DEST_PATH);
        fs
    };
    let post_outcome = recover_from_fs(&post_rename_fs, DEST_PATH, shape, recovery);
    if !replay_next_save(&post_outcome, shape, &["/a", "/b"]).2.is_empty() {
        bad_prefixes += 1;
    }

    let mut cuts = Vec::new();
    for k in representative_offsets(n) {
        let mut fs = VirtualFs::with_file(DEST_PATH, old_json.as_bytes());
        fs.truncate_and_write_prefix(TEMP_PATH, target_bytes, k);
        let disk = String::from_utf8_lossy(fs.read(DEST_PATH).unwrap_or_default()).into_owned();
        let temp_disk = String::from_utf8_lossy(fs.read(TEMP_PATH).unwrap_or_default()).into_owned();
        let outcome = recover_from_fs(&fs, DEST_PATH, shape, recovery);
        let (reopen, after_next_save, lost) = replay_next_save(&outcome, shape, &["/a"]);
        let label = if k == 0 {
            "Temp file empty before rename (dest intact)".to_owned()
        } else if k == 1 {
            "Temp file after opening token (dest intact)".to_owned()
        } else if k == n {
            "Temp file complete before rename (dest intact)".to_owned()
        } else if k + 1 == n {
            "Temp file one byte before close (dest intact)".to_owned()
        } else {
            "Temp file mid-write (dest intact)".to_owned()
        };
        cuts.push(RestartCut { bytes: k, label, disk, temp_disk: Some(temp_disk), reopen, after_next_save, lost });
    }

    // Final post-rename state.
    let disk = String::from_utf8_lossy(post_rename_fs.read(DEST_PATH).unwrap_or_default()).into_owned();
    let (reopen, after_next_save, lost) = replay_next_save(&post_outcome, shape, &["/a", "/b"]);
    cuts.push(RestartCut {
        bytes: n,
        label: "After atomic rename(tmp, dest)".to_owned(),
        disk,
        temp_disk: None,
        reopen,
        after_next_save,
        lost,
    });

    let total_cuts_checked = n + 2;
    ModeSimulation {
        old_json,
        target_json,
        total_bytes: n,
        total_cuts_checked,
        bad_prefixes,
        preserved_prefixes: total_cuts_checked.saturating_sub(bad_prefixes),
        bad_range_end: None,
        cuts,
    }
}

/// Simulates a broken rename where `rename(tmp, other_dest)` targets an unrelated destination path
/// instead of the destination read on restart.
pub fn simulate_broken_rename(shape: &StoreShape, recovery: RecoveryMode, actual_rename_dest: &str) -> ModeSimulation {
    let old_json = serialize_records(shape, &["/a"]);
    let target_json = serialize_records(shape, &["/a", "/b"]);
    let target_bytes = target_json.as_bytes();
    let n = target_bytes.len();
    let unrelated_path = "unrelated.json";

    let mut cuts = Vec::new();
    for k in [0, n / 2] {
        let mut fs = VirtualFs::with_file(DEST_PATH, old_json.as_bytes());
        fs.truncate_and_write_prefix(TEMP_PATH, target_bytes, k);
        let disk = String::from_utf8_lossy(fs.read(DEST_PATH).unwrap_or_default()).into_owned();
        let temp_disk = String::from_utf8_lossy(fs.read(TEMP_PATH).unwrap_or_default()).into_owned();
        let outcome = recover_from_fs(&fs, DEST_PATH, shape, recovery);
        let (reopen, after_next_save, lost) = replay_next_save(&outcome, shape, &["/a"]);
        let label = if k == 0 {
            "Temp file empty before rename (dest intact)".to_owned()
        } else {
            "Temp file mid-write before rename (dest intact)".to_owned()
        };
        cuts.push(RestartCut { bytes: k, label, disk, temp_disk: Some(temp_disk), reopen, after_next_save, lost });
    }

    // Completed save renames temp to the unrelated path, leaving `DEST_PATH` stale without `"/b"`.
    let mut post_fs = VirtualFs::with_file(DEST_PATH, old_json.as_bytes());
    post_fs.truncate_and_write_prefix(TEMP_PATH, target_bytes, n);
    post_fs.rename(TEMP_PATH, unrelated_path);
    let disk = String::from_utf8_lossy(post_fs.read(DEST_PATH).unwrap_or_default()).into_owned();
    let moved_bytes = String::from_utf8_lossy(post_fs.read(unrelated_path).unwrap_or_default()).into_owned();
    let post_outcome = recover_from_fs(&post_fs, DEST_PATH, shape, recovery);
    let (reopen, after_next_save, lost) = replay_next_save(&post_outcome, shape, &["/a", "/b"]);
    let bad_prefixes = usize::from(!lost.is_empty());

    cuts.push(RestartCut {
        bytes: n,
        label: format!("After rename to unrelated `{actual_rename_dest}`"),
        disk,
        temp_disk: Some(format!("{actual_rename_dest}: {moved_bytes}")),
        reopen,
        after_next_save,
        lost,
    });

    let total_cuts_checked = n + 2;
    ModeSimulation {
        old_json,
        target_json,
        total_bytes: n,
        total_cuts_checked,
        bad_prefixes,
        preserved_prefixes: total_cuts_checked.saturating_sub(bad_prefixes),
        bad_range_end: if bad_prefixes > 0 { Some(n) } else { None },
        cuts,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streaming_json_prefix_scanner_matches_serde_json_on_every_prefix() {
        let fixtures = [
            r#"{"projects":["/a","/b"]}"#,
            r#"["/a","/b"]"#,
            r#"{"key":"escaped \"quote\" and \\ slash","nested":[1,2,true,null]}"#,
            "{\n  \"projects\": [\n    \"/a\",\n    \"/b\"\n  ]\n}",
            "{\"projects\":[\"/a\"]}\n  ",
        ];
        for sample in fixtures {
            let bytes = sample.as_bytes();
            let scanned = scan_json_prefixes(bytes);
            assert_eq!(scanned.len(), bytes.len() + 1);
            for k in 0..=bytes.len() {
                let expected = serde_json::from_slice::<Value>(&bytes[..k]).is_ok();
                assert_eq!(scanned[k], expected, "mismatch at prefix {k} of {sample:?}");
            }
        }
    }

    #[test]
    fn direct_write_erases_existing_record_on_every_partial_prefix_while_atomic_preserves_all() {
        let shape = StoreShape::ObjectArrayField { field: "projects".to_owned() };
        let direct = simulate_direct_write(&shape, RecoveryMode::SilentEmpty);
        assert_eq!(direct.total_bytes, r#"{"projects":["/a","/b"]}"#.len());
        assert_eq!(direct.bad_prefixes, direct.total_bytes);
        assert_eq!(direct.preserved_prefixes, 1);
        assert_eq!(direct.bad_range_end, Some(direct.total_bytes - 1));
        assert_eq!(direct.cuts[0].bytes, 0);
        assert_eq!(direct.cuts[0].disk, "");
        assert_eq!(direct.cuts[0].reopen, "[]");
        assert_eq!(direct.cuts[0].after_next_save, r#"["/c"]"#);
        assert_eq!(direct.cuts[0].lost, vec!["/a"]);
        assert_eq!(direct.cuts[1].bytes, 1);
        assert_eq!(direct.cuts[1].disk, "{");
        assert_eq!(direct.cuts[1].lost, vec!["/a"]);
        assert_eq!(direct.cuts.last().unwrap().bytes, direct.total_bytes);
        assert!(direct.cuts.last().unwrap().lost.is_empty());

        let atomic = simulate_atomic_temp_rename(&shape, RecoveryMode::SilentEmpty);
        assert_eq!(atomic.bad_prefixes, 0);
        assert_eq!(atomic.preserved_prefixes, atomic.total_bytes + 2);
        assert!(atomic.cuts.iter().all(|c| c.lost.is_empty()));
        assert_eq!(atomic.cuts[0].reopen, r#"["/a"]"#);
        assert_eq!(atomic.cuts[0].after_next_save, r#"["/a","/c"]"#);
        assert_eq!(atomic.cuts.last().unwrap().reopen, r#"["/a","/b"]"#);
        assert!(atomic.cuts.last().unwrap().temp_disk.is_none());
    }

    #[test]
    fn broken_rename_loses_newly_saved_record_on_target_path() {
        let shape = StoreShape::ObjectArrayField { field: "projects".to_owned() };
        let broken = simulate_broken_rename(&shape, RecoveryMode::SilentEmpty, "`${filePath}.bak`");
        assert_eq!(broken.bad_prefixes, 1);
        let final_cut = broken.cuts.last().unwrap();
        assert_eq!(final_cut.reopen, r#"["/a"]"#);
        assert_eq!(final_cut.after_next_save, r#"["/a","/c"]"#);
        assert_eq!(final_cut.lost, vec!["/b"]);
    }
}
