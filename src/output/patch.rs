//! A move is one atomic patch. All formats consume the same file images.
use super::{Edit, Report};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fmt::Write;

pub(super) struct File {
    pub old_path: Option<String>,
    pub path: Option<String>,
    pub before: String,
    pub after: String,
    pub unified: String,
}

/// The planner owns the bytes. A partial set of edits is never an applicable fix.
pub(super) fn files(report: &Report, index: usize) -> Option<Vec<File>> {
    let mut edits = BTreeMap::new();
    for edit in &report.plan.moves[index].mv.edits {
        match edit {
            Edit::Rewrite { file, span, text } => edits.entry(*file).or_insert_with(Vec::new).push((*span, text.as_str())),
            Edit::Delete { decls } => {
                for &id in decls {
                    let (file, _) = report.program.symbols.decls[id];
                    edits.entry(file).or_default().push((report.program.decl(id).span, ""));
                }
            }
            _ => return None,
        }
    }
    let mut result = Vec::new();
    for (file, mut changes) in edits {
        let path = &report.program.files[file].path;
        let before = report.head.text(path)?;
        changes.sort_by_key(|(span, _)| *span);
        let mut after = String::new();
        let mut last = 0;
        for (span, text) in changes {
            after.push_str(before.get(last..span.start as usize)?);
            before.get(span.start as usize..span.end as usize)?;
            after.push_str(text);
            last = span.end as usize;
        }
        after.push_str(before.get(last..)?);
        if after != before.as_ref() {
            let mut file = File {
                old_path: Some(path.to_string()),
                path: Some(path.to_string()),
                before: before.to_string(),
                after,
                unified: String::new(),
            };
            file.unified = file.header();
            for hunk in hunks(&file.before.split_inclusive('\n').collect::<Vec<_>>(), &file.after.split_inclusive('\n').collect::<Vec<_>>())
            {
                file.unified.push_str(&hunk);
            }
            result.push(file);
        }
    }
    (!result.is_empty()).then_some(result)
}

fn quote(path: &str) -> String {
    if !path.contains(['"', '\\', '\r', '\n', '\t']) {
        return path.to_string();
    }
    format!("\"{}\"", path.replace('\\', "\\\\").replace('"', "\\\"").replace('\t', "\\t").replace('\r', "\\r").replace('\n', "\\n"))
}

impl File {
    fn header(&self) -> String {
        let old = self.old_path.as_deref();
        let new = self.path.as_deref();
        let a = quote(&format!("a/{}", old.or(new).expect("a path")));
        let b = quote(&format!("b/{}", new.or(old).expect("a path")));
        let mut header = format!("diff --git {a} {b}\n");
        match (old, new) {
            (None, _) => header.push_str("new file mode 100644\n"),
            (_, None) => header.push_str("deleted file mode 100644\n"),
            (Some(from), Some(to)) if from != to => {
                let _ = writeln!(header, "rename from {}\nrename to {}", quote(from), quote(to));
            }
            _ => {}
        }
        if self.before != self.after {
            let _ = writeln!(
                header,
                "--- {}\n+++ {}",
                if old.is_some() { &a } else { "/dev/null" },
                if new.is_some() { &b } else { "/dev/null" }
            );
        }
        header
    }

    pub(super) fn data(&self) -> Value {
        let mut offsets = self.unified.match_indices("\n@@ ").map(|(i, _)| i + 1).collect::<Vec<_>>();
        offsets.push(self.unified.len());
        let header = &self.unified[..offsets[0]];
        let hunks = offsets.windows(2).map(|w| &self.unified[w[0]..w[1]]).collect::<Vec<_>>();
        json!({"oldPath":self.old_path,"path":self.path,"header":header,"hunks":hunks})
    }
}

/// Match in-order equal lines, including repeated context on either side of an edit.
fn hunks(before: &[&str], after: &[&str]) -> Vec<String> {
    let mut positions = BTreeMap::new();
    for (i, &line) in after.iter().enumerate() {
        positions.entry(line).or_insert_with(Vec::new).push(i)
    }
    let mut changes = Vec::new();
    let (mut a, mut b) = (0, 0);
    while a < before.len() || b < after.len() {
        if a < before.len() && before.get(a) == after.get(b) {
            a += 1;
            b += 1;
            continue;
        }
        let (start, end) = (a, b);
        let mut best = (before.len(), after.len());
        for (i, &line) in before.iter().enumerate().skip(a) {
            if i - a >= best.0 - a + best.1 - b {
                break;
            }
            if let Some(matches) = positions.get(line)
                && let Some(&j) = matches.get(matches.partition_point(|&j| j < b))
                && i - a + j - b < best.0 - a + best.1 - b
            {
                best = (i, j);
            }
        }
        (a, b) = best;
        changes.push((start, end, a, b));
    }
    let mut result = Vec::new();
    let mut rest = changes.as_slice();
    while let Some(&(a, b, _, _)) = rest.first() {
        let mut n = 1;
        while n < rest.len() && rest[n].0 - rest[n - 1].2 <= 6 {
            n += 1
        }
        let (_, _, x, y) = rest[n - 1];
        let context = a.min(3);
        let tail = (before.len() - x).min(3);
        let first = a - context;
        let second = b - context;
        let removed = x + tail - first;
        let added = y + tail - second;
        let mut h = format!("@@ -{},{} +{},{} @@\n", first + usize::from(removed > 0), removed, second + usize::from(added > 0), added);
        let mut at = first;
        for &(start, end, x, y) in &rest[..n] {
            lines(&mut h, ' ', &before[at..start]);
            lines(&mut h, '-', &before[start..x]);
            lines(&mut h, '+', &after[end..y]);
            at = x;
        }
        lines(&mut h, ' ', &before[at..x + tail]);
        result.push(h);
        rest = &rest[n..];
    }
    result
}

fn lines(out: &mut String, prefix: char, lines: &[&str]) {
    for line in lines {
        out.push(prefix);
        out.push_str(line);
        if !line.ends_with('\n') {
            out.push_str("\n\\ No newline at end of file\n")
        }
    }
}

pub(super) fn fix(files: &[File]) -> Option<Vec<Value>> {
    files
        .iter()
        .map(|file| {
            let path = file.path.as_ref()?;
            if file.old_path.as_ref() != Some(path) {
                return None;
            }
            let mut a = file.before.as_str();
            let mut b = file.after.as_str();
            while let (Some(x), Some(y)) = (a.chars().next(), b.chars().next()) {
                if x != y {
                    break;
                }
                a = &a[x.len_utf8()..];
                b = &b[y.len_utf8()..];
            }
            let start = file.before.len() - a.len();
            while let (Some(x), Some(y)) = (a.chars().next_back(), b.chars().next_back()) {
                if x != y {
                    break;
                }
                a = &a[..a.len() - x.len_utf8()];
                b = &b[..b.len() - y.len_utf8()];
            }
            let span = super::Span {
                start: start as u32,
                end: (start + a.len()) as u32,
                line: 1 + file.before[..start].matches('\n').count() as u32,
                column: 1,
            };
            Some(json!({"artifactLocation":super::evidence::artifact(path),"replacements":[{
                "deletedRegion":super::evidence::region(Some(&file.before),span),"insertedContent":{"text":b}
            }]}))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn headers_and_hunks_round_trip_including_crlf_and_missing_final_newlines() {
        let before = "a\r\nb\r\nc\nd\ne\nf\ng\nh\ni\nj\nk".to_owned();
        let after = "ä\r\nb\r\nc\nd\ne\nf\ng\nh\ni\nj\n🍎".to_owned();
        let mut file = File { old_path: Some("old.ts".into()), path: Some("new.ts".into()), before, after, unified: String::new() };
        file.unified = file.header()
            + &hunks(&file.before.split_inclusive('\n').collect::<Vec<_>>(), &file.after.split_inclusive('\n').collect::<Vec<_>>())
                .concat();
        let data = file.data();
        assert_eq!(data["hunks"].as_array().unwrap().len(), 2);
        assert!(data["header"].as_str().unwrap().contains("rename from old.ts\nrename to new.ts"));
        assert!(data["hunks"][0].as_str().unwrap().contains("-a\r\n+ä\r\n"));
        assert!(data["hunks"][1].as_str().unwrap().ends_with("+🍎\n\\ No newline at end of file\n"));
        assert!(fix(&[file]).is_none());
    }
}
