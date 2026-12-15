mod support;

use slopzero::config::{Filters, Policy};
use slopzero::front::rewrite::issue_path::{IssueComparison, verify_composed_patch};
use slopzero::plan::issue_path::{ConsolidateIssuePath, judge_and_verify};
use slopzero::plan::patch::{FileOp, Patch};
use slopzero::plan::{Budget, Generator, PlanCx};
use slopzero::rules::issue_path::prove;
use slopzero::snapshot::Snapshot;
use slopzero::targets::Extents;
use slopzero::{diff, impact, plan, program, targets};
use tempfile::TempDir;

const RULE: &str = "inherited-error-node";
const PARENT: &str = r#"if (!terminal) {
            curr[el] = curr[el] || { _errors: [] };
          } else {
            curr[el] = curr[el] || { _errors: [] };
            curr[el]._errors.push(mapper(issue));
          }
          curr = curr[el];"#;
const FIX: &str = r#"if (!Object.prototype.hasOwnProperty.call(curr, el)) {
            if (el === "__proto__") {
              Object.defineProperty(curr, el, { value: { _errors: [] }, writable: true, enumerable: true, configurable: true });
            } else {
              curr[el] = { _errors: [] };
            }
          }
          curr = curr[el];
          if (terminal) curr._errors.push(mapper(issue));"#;
const FACTORY: &str = r#"function node<T>(obj: any, key: PropertyKey, make: () => T): T {
  if (!Object.prototype.hasOwnProperty.call(obj, key)) {
    if (key === "__proto__") {
      Object.defineProperty(obj, key, { value: make(), writable: true, enumerable: true, configurable: true });
    } else {
      obj[key] = make();
    }
  }
  return obj[key];
}
export function flatten(error: Group) {
  const fields: Record<PropertyKey, string[]> = {};
  for (const issue of error.issues) {
    node<string[]>(fields, issue.path[0], () => []).push(issue.message);
  }
  return fields;
}
"#;
const FORMAT: &str = r#"type Issue = { path: PropertyKey[]; message: string; code: string; nested: Group[] };
type Group = { issues: Issue[] };
export function format(error: Group, mapper = (issue: Issue) => issue.message) {
  const fieldErrors: { _errors: string[] } = { _errors: [] } as any;
  const processError = (error: Group, prefix: PropertyKey[] = []) => {
    for (const issue of error.issues) {
      if (issue.code === "union") {
        issue.nested.map(child => processError(child, [...prefix, ...issue.path]));
      } else if (issue.code === "key") {
        processError(issue.nested[0], [...prefix, ...issue.path]);
      } else if (issue.code === "element") {
        processError(issue.nested[1], [...prefix, ...issue.path]);
      } else {
        const fullpath = [...prefix, ...issue.path];
        if (fullpath.length === 0) {
          (fieldErrors as any)._errors.push(mapper(issue));
        } else {
          let curr: any = fieldErrors;
          let i = 0;
          while (i < fullpath.length) {
            const el = fullpath[i]!;
            const terminal = i === fullpath.length - 1;
            WALK
            i++;
          }
        }
      }
    }
  };
  processError(error);
  return fieldErrors;
}
"#;

fn tree(fixed: bool, renamed: bool) -> Vec<(String, String)> {
    let v3 = FORMAT
        .replace("        const fullpath = [...prefix, ...issue.path];\n", "")
        .replace("fullpath", "issue.path")
        .replace("PropertyKey[]", "(string | number)[]")
        .replace("WALK", if fixed { FIX } else { PARENT });
    let v4 = if fixed {
        format!(
            "{FACTORY}{}",
            FORMAT.replace(
                "WALK",
                "curr = node(curr, el, () => ({ _errors: [] as string[] }));\n            if (terminal) curr._errors.push(mapper(issue));"
            )
        )
    } else {
        FORMAT.replace("WALK", PARENT)
    };
    let files = [
        ("package.json", r#"{"name":"shape","type":"module","exports":{".":"./src/v3/ZodError.ts","./next":"./src/v4/core/errors.ts"}}"#),
        (
            "tsconfig.json",
            r#"{"compilerOptions":{"strict":true,"target":"ES2022","module":"ESNext","moduleResolution":"Bundler","noEmit":true}}"#,
        ),
        ("src/v3/ZodError.ts", &v3),
        ("src/v4/core/errors.ts", &v4),
    ];
    let rename = |s: &str| {
        if !renamed {
            return s.to_owned();
        }
        s.replace("src/v3/ZodError.ts", "lib/previous/legacy.ts")
            .replace("src/v4/core/errors.ts", "lib/current/tree/nested.ts")
            .replace("curr[", "cursor[")
            .replace("curr:", "cursor:")
            .replace("curr =", "cursor =")
            .replace("curr.", "cursor.")
            .replace("(curr,", "(cursor,")
            .replace("node(", "ensure(")
            .replace("node<", "ensure<")
            .replace("issue", "problem")
            .replace("path", "route")
            .replace("fieldErrors", "tree")
            .replace("mapper", "render")
            .replace("_errors", "messages")
            .replace("terminal", "last")
    };
    files.into_iter().map(|(p, s)| (rename(p), rename(s))).collect()
}

fn analyze(files: &[(String, String)]) -> (program::Analysis, Policy) {
    let refs: Vec<_> = files.iter().map(|(p, s)| (p.as_str(), s.as_str())).collect();
    let snapshot = Snapshot::from_texts(&refs);
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    (program::analyze(&snapshot, &policy).unwrap(), policy)
}

fn scan(files: &[(String, String)]) -> Vec<serde_json::Value> {
    let td = TempDir::new().unwrap();
    for (p, s) in files {
        support::write(td.path(), p, s);
    }
    support::default_cli_proof_findings(td.path(), RULE, None).1
}

#[test]
fn parent_and_fixed_histories() {
    for (fixed, from, to, expected) in [
        (false, "", "", "parent"),
        (false, "curr[el] = curr[el] ||", "curr[el] ??=", "parent"),
        (false, "curr[el] = curr[el] ||", "if (!curr[el]) curr[el] =", "parent"),
        (false, "{ _errors: [] } as any", "Object.assign(Object.create(null), { _errors: [] })", "nested"),
        (true, "", "", "safe"),
        (true, "!Object.prototype.hasOwnProperty.call(curr, el)", "Object.hasOwn(curr, el) === false", "safe"),
        (true, "!Object.prototype.hasOwnProperty.call(curr, el)", "!Object.getOwnPropertyDescriptor(curr, el)", "safe"),
        (true, "!Object.prototype.hasOwnProperty.call(obj, key)", "!(key in obj)", "single"),
        (true, "!Object.prototype.hasOwnProperty.call", "in", "parent"),
    ] {
        let mut files = tree(fixed, false);
        for (_, s) in &mut files {
            *s = if to == "in" {
                s.replace("!Object.prototype.hasOwnProperty.call(curr, el)", "!(el in curr)")
                    .replace("!Object.prototype.hasOwnProperty.call(obj, key)", "!(key in obj)")
            } else {
                s.replace(from, to)
            };
        }
        let (analysis, _) = analyze(&files);
        let proofs: Vec<_> = analysis.program.files.iter().flat_map(|f| f.issue_paths.iter().map(prove)).collect();
        let failures = match expected {
            "parent" => 7938,
            "nested" => 6516,
            "single" => 3969,
            _ => 0,
        };
        assert_eq!(proofs.iter().map(|p| p.histories).sum::<usize>(), 8736, "{to}: {proofs:?}");
        assert_eq!(proofs.iter().map(|p| p.failures).sum::<usize>(), failures, "{to}");
        for p in &proofs {
            if p.failures > 0 {
                assert_eq!(p.shortest.as_deref(), Some(if expected == "nested" { &["a", "valueOf"][..] } else { &["valueOf"][..] }));
            }
        }
        let matches = proofs.iter().filter(|p| p.failures > 0).count();
        assert_eq!(analysis.findings.iter().filter(|f| f.rule.name() == RULE).count(), matches);
        if !from.is_empty() {
            continue;
        }
        let findings = scan(&files);
        assert_eq!(findings.len(), proofs.iter().filter(|p| p.failures > 0).count(), "{to}: {findings:?}");
        assert!(findings.iter().all(|f| f["priority"] == "P1"), "{findings:?}");
    }
}

#[test]
fn unsupported_trees_abstain() {
    for (from, to) in [
        ("{ _errors: [] } as any", "Object.create(custom)"),
        ("{ _errors: [] } as any", "new Proxy({ _errors: [] }, {})"),
        ("type Issue", "const Object = globalThis.Object; type Issue"),
        ("const processError", "expose(fieldErrors); const processError"),
        ("curr[el]._errors.push(mapper(issue))", "curr[el]._errors.push(issue)"),
        ("issue.path", "issue.path.filter(allowed)"),
        ("if (issue.code", "if (issue.path.includes('valueOf')) continue; if (issue.code"),
    ] {
        let mut files = tree(false, false);
        for (_, s) in &mut files {
            *s = s.replace(from, to);
        }
        assert!(analyze(&files).0.program.files.iter().all(|f| f.issue_paths.is_empty()), "{to}");
    }
}

fn mutate(analysis: &program::Analysis, patch: &Patch, from: &str, to: &str) -> Patch {
    let mut ops = patch.ops.clone();
    let mut changed = false;
    for op in &mut ops {
        let text = match op {
            FileOp::Create(_, text) if !from.starts_with('/') => text,
            FileOp::Replace(_, _, text) if from.starts_with('/') => text,
            _ => continue,
        };
        if text.contains(from) {
            *text = text.replace(from, to).into();
            changed = true;
        }
    }
    assert!(changed, "missing {from}");
    Patch::from_ops(&analysis.program.snapshot, ops).unwrap()
}

#[test]
fn both_oracles_check_the_three_file_plan_and_mutations() {
    for renamed in [false, true] {
        let files = tree(true, renamed);
        let (analysis, policy) = analyze(&files);
        let program = &analysis.program;
        let mut reported = diff::full_scan(program, analysis.findings.clone(), &policy);
        reported.retain(|r| matches!(r.finding.rule.name(), "deep-nesting" | "cognitive-complexity"));
        let model = impact::Model::new(program);
        let impacts: Vec<_> = reported.iter().map(|r| model.impact(r)).collect();
        let targets = targets::synthesize(&reported, &impacts, &Extents::of(program, |_| true), &program.snapshot);
        let cx = PlanCx { program, policy: &policy, reported: &reported, targets: &targets, budget: Budget::unlimited() };
        let seeds = ConsolidateIssuePath.seeds(&cx);
        assert_eq!(
            seeds.len(),
            1,
            "{:?} {:?}",
            program.files.iter().map(|f| &f.issue_paths).collect::<Vec<_>>(),
            reported.iter().map(|r| r.finding.rule.name()).collect::<Vec<_>>()
        );
        let patch = plan::patch::materialize(program, &seeds[0].edits).unwrap();
        let verdict = judge_and_verify(&analysis, &policy, &patch).unwrap();
        assert!(verdict.regressions.is_empty(), "{:?}", verdict.regressions);
        assert!(verdict.closed >= 4, "{}", verdict.closed);
        assert_eq!(
            verdict.comparison,
            Some(IssueComparison { rows: 16, different_rows: 0, histories: [2945, 5633], different_histories: 0 })
        );
        let plan = plan::run(program, &policy, &reported, &targets, analysis.findings.clone());
        assert!(plan.endstate.verified_zero_regressions);
        let patch = &plan.endstate.patch;
        assert_eq!(patch.files.len(), 3, "{:?}", plan.blocked);
        assert!(verify_composed_patch(program, patch));
        let next = program::analyze(&patch.apply(&program.snapshot).unwrap(), &policy).unwrap();
        assert!(next.program.files.iter().all(|f| f.issue_paths.is_empty()));
        assert!(!next.findings.iter().any(|f| matches!(f.rule.name(), "deep-nesting" | "cognitive-complexity")));
        let field = if renamed { "messages" } else { "_errors" };
        let eager = format!("const mapped = mapper(issue);\n    if (terminal) curr.{field}.push(mapped);");
        let append = format!("if (terminal) curr.{field}.push(mapper(issue));");
        for (from, to, rows, histories) in
            [("path()[i]", "path()[0]", 16, 2462), (".push(mapper(issue))", ".unshift(mapper(issue))", 4, 128), (&append, &eager, 16, 5109)]
        {
            let broken = mutate(&analysis, patch, from, to);
            let verdict = judge_and_verify(&analysis, &policy, &broken).unwrap();
            assert!(verdict.regressions.is_empty(), "{to}: {:?}", verdict.regressions);
            assert_eq!(
                verdict.comparison,
                Some(IssueComparison { rows: 16, different_rows: rows, histories: [2945, 5633], different_histories: histories })
            );
            assert!(!verify_composed_patch(program, &broken));
        }
        for (from, to) in [
            ("i++;", "observe(); i++;"),
            ("writable: true", "writable: false"),
            ("length - 1", "length - 2"),
            ("/issuePath", "/disconnected"),
        ] {
            assert!(!verify_composed_patch(program, &mutate(&analysis, patch, from, to)), "{to}");
        }
        let broken = mutate(&analysis, patch, "i: number = 0", "i: number = \"0\"");
        let verdict = judge_and_verify(&analysis, &policy, &broken).unwrap();
        assert!(verdict.regressions.iter().any(|(_, m)| m.contains("TS2322")), "{:?}", verdict.regressions);
    }
}
