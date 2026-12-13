//! Only a file's own syntax and local rule results survive a change to another file.

use crate::config::Policy;
use crate::finding::{Finding, RuleId};
use crate::front::{self, FilePolicy};
use crate::model::{FileFacts, FileKind, JsxRuntime, Program, RepoPath};
use crate::workspace::Workspace;
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(PartialEq, Eq)]
struct Inputs {
    kind: FileKind,
    jsx: JsxRuntime,
    released: bool,
    bin: bool,
    strict: bool,
    limits: BTreeMap<RuleId, u32>,
}

pub(crate) struct Local {
    inputs: Inputs,
    pub(super) findings: Arc<[Finding]>,
}

pub(super) fn analyze(
    path: &RepoPath,
    text: &Arc<str>,
    workspace: &Workspace,
    policy: &Policy,
    base: Option<&Program>,
) -> (FileFacts, Local) {
    let package = workspace.package_of(path);
    let inputs = Inputs {
        kind: workspace.kind(path, text),
        jsx: package.map_or(JsxRuntime::Unknown, |p| p.jsx),
        released: package.is_some_and(|p| p.released()),
        bin: workspace.is_bin(path),
        strict: policy.strict,
        limits: policy.limits(path),
    };
    if let Some(base) = base
        && let Some(file) = base.file(path)
        && let Some(previous) = base.local.get(file)
        && previous.inputs == inputs
        && base.snapshot.text(path).is_some_and(|old| Arc::ptr_eq(old, text) || old == text)
    {
        #[cfg(feature = "profiling")]
        super::profile::REUSED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return (base.files[file].untyped(), Local { inputs, findings: previous.findings.clone() });
    }

    let file = FilePolicy { kind: inputs.kind, jsx: inputs.jsx, released: inputs.released, bin: inputs.bin, policy };
    let analysis = front::analyze_file(path, text, &file);
    (analysis.facts, Local { inputs, findings: analysis.findings.into() })
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::model::{Program, RepoPath};
    use crate::program::{build, rebuild};
    use crate::snapshot::Snapshot;
    use std::collections::BTreeSet;

    fn policy(snapshot: &Snapshot) -> Policy {
        Policy::load(snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap()
    }

    fn shared(base: &Program, head: &Program, path: &str) -> bool {
        let path = RepoPath::new(path);
        std::ptr::eq(&*base.files[base.file(&path).unwrap()], &*head.files[head.file(&path).unwrap()])
    }

    fn same_as_cold(base: &Program, next: &Snapshot) -> Program {
        let policy = policy(next);
        // A missing hint cannot authorize stale facts.
        let (warm, findings) = rebuild(base, next, &policy, &BTreeSet::new()).unwrap();
        let (cold, expected) = build(next, &policy).unwrap();
        assert_eq!(format!("{findings:?}"), format!("{expected:?}"));
        assert_eq!(warm.files.len(), cold.files.len());
        for (warm, cold) in warm.files.iter().zip(&cold.files) {
            assert_eq!(warm.path, cold.path);
            assert_eq!(warm.oracle_types, cold.oracle_types, "{}", warm.path);
        }
        warm
    }

    #[test]
    fn changing_an_imported_return_reuses_syntax_but_invalidates_types() {
        let reader = ("read.ts", "import { get } from './source'\nexport function read() { return get().length }\n");
        let parser_error = ("bad.ts", "export const = 1\n");
        let snapshot = Snapshot::from_texts(&[reader, parser_error, ("source.ts", "export function get() { return 'abcd' }\n")]);
        let (base, _) = build(&snapshot, &policy(&snapshot)).unwrap();
        let next = Snapshot::from_texts(&[
            ("a.ts", "export const a = 1"),
            reader,
            parser_error,
            ("source.ts", "export function get() { return null }\n"),
        ]);
        let warm = same_as_cold(&base, &next);
        assert!(shared(&base, &warm, "read.ts"));
        assert!(shared(&base, &warm, "bad.ts"));
        assert!(!shared(&base, &warm, "source.ts"));
        let reader = RepoPath::new("read.ts");
        assert_ne!(base.files[base.file(&reader).unwrap()].oracle_types, warm.files[warm.file(&reader).unwrap()].oracle_types);
    }

    #[test]
    fn changes_to_the_package_or_its_limits_recheck_unchanged_sources() {
        let source = ("index.ts", "// left here for a test\nexport const version = 1\n");
        let package = ("package.json", r#"{"private":true}"#);
        let snapshot = Snapshot::from_texts(&[source, package]);
        let (base, _) = build(&snapshot, &policy(&snapshot)).unwrap();
        for change in
            [("tsconfig.json", r#"{"compilerOptions":{"jsx":"react-jsx"}}"#), (".slopzero.toml", "[rules]\nlong-comment = { max = 1 }")]
        {
            let warm = same_as_cold(&base, &Snapshot::from_texts(&[source, package, change]));
            assert!(!shared(&base, &warm, "index.ts"));
        }
    }
}
