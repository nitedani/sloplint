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
    pub(crate) findings: Arc<[Finding]>,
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

    fn types(program: &Program, path: &str) -> std::sync::Arc<crate::model::SpanTypes> {
        let file = program.file(&RepoPath::new(path)).unwrap();
        let types = &program.files[file].oracle_types;
        assert!(!types.is_empty(), "{path}");
        types.clone()
    }

    #[test]
    fn only_projects_that_observed_the_change_lose_checker_results() {
        let inputs = |value| {
            Snapshot::from_texts(&[
                ("read/tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#),
                ("read/main.ts", "import { get } from '../api/source'\nexport function read() { return get().length }"),
                ("api/tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#),
                ("api/source.ts", value),
                ("other/tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#),
                ("other/main.ts", "export function other(s: string) { return s.length }"),
            ])
        };
        let original = inputs("export function get() { return 'OK' }");
        let (base, _) = build(&original, &policy(&original)).unwrap();
        let same_bytes = same_as_cold(&base, &original);
        assert!(std::sync::Arc::ptr_eq(&types(&base, "read/main.ts"), &types(&same_bytes, "read/main.ts")));
        let edited = inputs("export function get() { return null }");
        let warm = same_as_cold(&base, &edited);
        assert_ne!(types(&base, "read/main.ts"), types(&warm, "read/main.ts"));
        assert!(std::sync::Arc::ptr_eq(&types(&base, "other/main.ts"), &types(&warm, "other/main.ts")));
    }

    #[test]
    fn policy_and_config_recheck_the_diagnostics_of_unchanged_files() {
        let code = ("a.ts", "async function save() {}\nsave()\nexport function test(s: string) { return s.length }");
        let original = Snapshot::from_texts(&[code, ("tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#)]);
        let (base, raw) = build(&original, &policy(&original)).unwrap();
        assert!(raw.iter().any(|f| f.rule.name() == "floating-promise"));
        let disabled = ["floating-promise".to_owned()];
        let muted = Policy::load(&original, &Filters { strict: false, only: &[], ignore: &disabled, allow: None }).unwrap();
        let (_, warm) = rebuild(&base, &original, &muted, &BTreeSet::new()).unwrap();
        let (_, cold) = build(&original, &muted).unwrap();
        assert_eq!(format!("{warm:?}"), format!("{cold:?}"));
        assert!(!warm.iter().any(|f| f.rule.name() == "floating-promise"));
        let edited = Snapshot::from_texts(&[code, ("tsconfig.json", r#"{"compilerOptions":{"strict":false}}"#)]);
        let warm = same_as_cold(&base, &edited);
        assert_ne!(types(&base, "a.ts"), types(&warm, "a.ts"));
    }

    #[test]
    fn installed_declarations_are_checked_even_after_a_negative_lookup() {
        use std::fs;
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::write(root.join("tsconfig.json"), r#"{"compilerOptions":{"strict":true,"moduleResolution":"bundler","module":"esnext"}}"#)
            .unwrap();
        fs::write(root.join("index.ts"), "import { get } from 'sample'\nexport function read() { return get().length }").unwrap();
        let read = || Snapshot::from_worktree(&crate::snapshot::locate(root).unwrap()).unwrap();
        let original = read();
        let (base, _) = build(&original, &policy(&original)).unwrap();
        let lib = root.join("node_modules/sample");
        fs::create_dir_all(&lib).unwrap();
        let file = lib.join("index.d.ts");
        fs::write(&file, "export declare function get(): string").unwrap();
        let added = same_as_cold(&base, &read());
        assert_ne!(types(&base, "index.ts"), types(&added, "index.ts"));
        fs::write(&file, "export declare function get(): number").unwrap();
        let changed = same_as_cold(&added, &read());
        assert_ne!(types(&added, "index.ts"), types(&changed, "index.ts"));
        fs::remove_file(&file).unwrap();
        let removed = same_as_cold(&changed, &read());
        assert_eq!(types(&base, "index.ts"), types(&removed, "index.ts"));
    }
}
