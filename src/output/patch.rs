//! Render the checked file images directly. Every format uses the same unified bytes.
use crate::plan::patch::{FileChange, FileOp, Patch};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use xxhash_rust::xxh3::xxh3_128;

fn digest(bytes: &str) -> String {
    format!("{:032x}", xxh3_128(bytes.as_bytes()))
}

/// An identifier binds the full file images, including lines outside the displayed hunks.
pub(super) fn register(table: &mut Vec<Value>, patch: &Patch) -> Option<String> {
    if patch.files.is_empty() {
        return None;
    }
    let renamed: BTreeMap<_, _> = patch
        .ops
        .iter()
        .filter_map(|op| match op {
            FileOp::Rename(from, to) => Some((to, from.as_str())),
            _ => None,
        })
        .collect();
    let files = patch
        .files
        .iter()
        .map(|file| {
            let mut offsets = file.unified.match_indices("\n@@ ").map(|(i, _)| i + 1).collect::<Vec<_>>();
            offsets.push(file.unified.len());
            let header = &file.unified[..offsets[0]];
            let hunks = offsets.windows(2).map(|w| &file.unified[w[0]..w[1]]).collect::<Vec<_>>();
            let name = file.path.as_str();
            json!({
                "oldPath":file.before.as_ref().map(|_| name), "path":file.after.as_ref().map(|_| name),
                "renamedFrom":renamed.get(&file.path), "beforeHash":file.before.as_deref().map(digest),
                "afterHash":file.after.as_deref().map(digest), "header":header, "hunks":hunks
            })
        })
        .collect::<Vec<_>>();
    let id = format!("patch-{:032x}", xxh3_128(&serde_json::to_vec(&files).expect("patch data")));
    if !table.iter().any(|entry| entry["id"] == id) {
        table.push(json!({"id":id, "files":files}));
    }
    Some(id)
}

/// SARIF replacements apply to existing artifacts only. Creations, renames and removals
/// remain available as complete git patches in the run properties.
pub(super) fn fix(files: &[FileChange]) -> Option<Vec<Value>> {
    files
        .iter()
        .map(|file| {
            let path = file.path.as_str();
            let before = file.before.as_deref()?;
            let mut a = before;
            let mut b = file.after.as_deref()?;
            while let (Some(x), Some(y)) = (a.chars().next(), b.chars().next()) {
                if x != y {
                    break;
                }
                a = &a[x.len_utf8()..];
                b = &b[y.len_utf8()..];
            }
            let start = before.len() - a.len();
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
                line: 1 + before[..start].matches('\n').count() as u32,
                column: 1,
            };
            Some(json!({"artifactLocation":super::evidence::artifact(path),"replacements":[{
                "deletedRegion":super::evidence::region(Some(before),span),"insertedContent":{"text":b}
            }]}))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::RepoPath;
    use crate::plan::{Plan, dag::DagNode};
    use crate::snapshot::Snapshot;

    #[test]
    fn constraints_preserve_conjunctions_and_distinguish_optional_gains() {
        let mut plan = Plan::default();
        plan.dag.nodes = (0..5).map(|id| DagNode { id, move_index: id, ..Default::default() }).collect();
        let node = &mut plan.dag.nodes[4];
        node.requirements = vec![vec![0, 1], vec![2]];
        node.requires = vec![0, 1, 2];
        node.benefits_after = vec![3];
        let dag = super::super::dag_json(&plan);
        let row = &dag["nodes"][4];
        assert_eq!(row["requiresAny"], json!([[0, 1], [2]]));
        assert_eq!(row["benefitsAfter"], json!([3]));
        assert_eq!(row["requires"], Value::Null);
    }

    #[test]
    fn the_registered_patch_is_exact_and_includes_renames_and_unedited_context() {
        let a = RepoPath::new("one.ts");
        let b = RepoPath::new("two.ts");
        let c = RepoPath::new("three.ts");
        let original = Snapshot::from_texts(&[("one.ts", "old\r\nA\nB\nC\nD\nE\nF\nG\nH\nI\nlast"), ("two.ts", "export const x = 1")]);
        let patch = Patch::from_ops(
            &original,
            vec![FileOp::Replace(a.clone(), 0..3, "ä".into()), FileOp::Replace(a.clone(), 23..27, "🍎".into()), FileOp::Rename(b, c)],
        )
        .unwrap();
        let mut table = vec![];
        let id = register(&mut table, &patch);
        assert!(id.is_some());
        assert_eq!(register(&mut table, &patch), id);
        assert_eq!(table.len(), 1);
        let files = table[0]["files"].as_array().unwrap();
        assert_eq!(files.len(), 3);
        assert!(files.iter().any(|f| f["renamedFrom"] == "two.ts"));
        for (f, actual) in files.iter().zip(&patch.files) {
            let mut raw = f["header"].as_str().unwrap().to_string();
            for hunk in f["hunks"].as_array().unwrap() {
                raw.push_str(hunk.as_str().unwrap());
            }
            assert_eq!(raw, actual.unified);
        }
        let hunks = files[0]["hunks"].as_array().unwrap();
        assert_eq!(hunks.len(), 2);
        assert!(hunks[0].as_str().unwrap().contains("-old\r\n+ä\r\n"));
        assert!(hunks[1].as_str().unwrap().ends_with("+🍎\n\\ No newline at end of file\n"));
        assert!(fix(&patch.files).is_none());
        let mut changed = patch.clone();
        changed.files[0].before = Some(original.text(&a).unwrap().replace('E', "Z").into());
        assert_ne!(register(&mut table, &changed), id);
    }
}
