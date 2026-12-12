use std::collections::{HashMap, HashSet};
use std::ops::RangeInclusive;
use std::path::Path;
use std::process::Command;

#[derive(Debug, Clone, Default)]
pub struct DiffScope {
    /// Relative paths touched by `<base>...HEAD` or working tree changes.
    pub changed_files: HashSet<String>,
    /// Added/modified 1-based line ranges per changed file.
    pub changed_lines: HashMap<String, Vec<RangeInclusive<usize>>>,
}

impl DiffScope {
    pub fn from_git(root: &Path, base_ref: &str) -> Result<Self, String> {
        let range = if base_ref.contains("..") {
            base_ref.to_string()
        } else {
            format!("{base_ref}...HEAD")
        };

        let out = Command::new("git")
            .args(["-c", "core.quotepath=off", "diff", "-U0", "--no-color", &range])
            .current_dir(root)
            .output()
            .map_err(|e| format!("failed to run git diff: {e}"))?;

        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            return Err(format!("git diff {range} failed: {}", stderr.trim()));
        }

        let mut scope = parse_unified_diff(&String::from_utf8_lossy(&out.stdout), base_ref);

        // Also include uncommitted working-tree changes when linting locally.
        if !base_ref.contains("..") {
            if let Ok(wt) = Command::new("git")
                .args(["-c", "core.quotepath=off", "diff", "-U0", "--no-color", "HEAD"])
                .current_dir(root)
                .output()
                && wt.status.success()
            {
                let extra = parse_unified_diff(&String::from_utf8_lossy(&wt.stdout), base_ref);
                scope.changed_files.extend(extra.changed_files);
                for (k, v) in extra.changed_lines {
                    scope.changed_lines.entry(k).or_default().extend(v);
                }
            }
            if let Ok(untracked) = Command::new("git")
                .args(["ls-files", "--others", "--exclude-standard"])
                .current_dir(root)
                .output()
                && untracked.status.success()
            {
                for line in String::from_utf8_lossy(&untracked.stdout).lines() {
                    let p = line.trim();
                    if !p.is_empty() {
                        scope.changed_files.insert(p.to_string());
                        scope
                            .changed_lines
                            .entry(p.to_string())
                            .or_default()
                            .push(1..=usize::MAX);
                    }
                }
            }
        }

        Ok(scope)
    }

    pub fn touches_file(&self, rel_path: &str) -> bool {
        self.changed_files.contains(rel_path)
    }

    pub fn touches_line(&self, rel_path: &str, line: usize) -> bool {
        let Some(ranges) = self.changed_lines.get(rel_path) else {
            return false;
        };
        ranges.iter().any(|r| r.contains(&line))
    }

    pub fn touches_span(&self, rel_path: &str, start: usize, end: usize) -> bool {
        let Some(ranges) = self.changed_lines.get(rel_path) else {
            return false;
        };
        ranges.iter().any(|r| *r.start() <= end && *r.end() >= start)
    }
}

pub fn parse_unified_diff(diff: &str, _base_ref: &str) -> DiffScope {
    let mut scope = DiffScope::default();
    let mut cur_file: Option<String> = None;

    for line in diff.lines() {
        if let Some(rest) = line.strip_prefix("+++ b/") {
            let path = rest.trim_end_matches('\t').to_string();
            scope.changed_files.insert(path.clone());
            cur_file = Some(path);
        } else if line.starts_with("+++ /dev/null") {
            cur_file = None;
        } else if line.starts_with("@@ ")
            && let Some(file) = &cur_file
            && let Some(range) = parse_hunk_new_range(line)
        {
            scope.changed_lines.entry(file.clone()).or_default().push(range);
        }
    }

    scope
}

fn parse_hunk_new_range(header: &str) -> Option<RangeInclusive<usize>> {
    // Format: @@ -a,b +c,d @@ ...
    let plus_part = header.split('+').nth(1)?;
    let span = plus_part.split_whitespace().next()?;
    let (start_s, count_s) = match span.split_once(',') {
        Some((s, c)) => (s, Some(c)),
        None => (span, None),
    };
    let start: usize = start_s.parse().ok()?;
    let count: usize = match count_s {
        Some(c) => c.parse().ok()?,
        None => 1,
    };
    if count == 0 {
        return None;
    }
    Some(start..=start.saturating_add(count - 1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_added_ranges() {
        let diff = "\
diff --git a/src/a.ts b/src/a.ts
--- a/src/a.ts
+++ b/src/a.ts
@@ -10,0 +11,3 @@
+x
+y
+z
@@ -20,2 +23,0 @@
-old
-old2
@@ -30 +31 @@
-a
+b
";
        let s = parse_unified_diff(diff, "main");
        assert!(s.touches_file("src/a.ts"));
        assert!(s.touches_line("src/a.ts", 11));
        assert!(s.touches_line("src/a.ts", 13));
        assert!(!s.touches_line("src/a.ts", 14));
        assert!(s.touches_line("src/a.ts", 31));
        assert!(s.touches_span("src/a.ts", 9, 12));
    }
}
