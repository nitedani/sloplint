//! One gate for every finding: a `slopzero-ignore` directive hides a finding that compares the
//! change with its base, as it hides any other.

mod support;

use support::{commit, json, repo, rules, write};

const BASE: &str = "export function pick(a: number, b: number, mode: string): string {\n  return mode\n}\n";

/// `pick` with its cognitive complexity raised from 0 to 18.
const BRANCHY: &str = "export function pick(a: number, b: number, mode: string): string {
  if (mode === 'x') {
    if (a > b) {
      for (let i = 0; i < a; i++) {
        if (i === b) return 'hit'
      }
    } else if (a < b) {
      return 'low'
    }
  } else if (mode === 'y') {
    while (a > 0) {
      if (a % 2 === 0 && b > 0) a -= b
      a--
    }
  }
  return 'none'
}
";

#[test]
fn a_directive_hides_a_delta_finding_and_is_not_unused() {
    let td = repo(&[("src/pick.ts", BASE)]);
    let dir = td.path();
    write(dir, "src/pick.ts", BRANCHY);
    commit(dir, "branch");
    let (_, report) = json(dir, &["--diff", "main..HEAD"]);
    assert_eq!(rules(&report), ["complexity-regression"], "{report}");
    assert_eq!(report["findings"][0]["message"], "cognitive complexity rose from 0 to 18");

    let directive = "// slopzero-ignore complexity-regression: the branching mirrors the spec table\n";
    write(dir, "src/pick.ts", &format!("{directive}{BRANCHY}"));
    commit(dir, "suppress");
    let (_, report) = json(dir, &["--diff", "main..HEAD"]);
    assert_eq!(rules(&report), ["suppression-added"], "{report}");

    let (status, report) = json(dir, &[]);
    assert_eq!((status, rules(&report)), (0, Vec::<String>::new()), "a full scan has no base, so the directive is not unused: {report}");
}
