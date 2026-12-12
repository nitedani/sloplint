//! The cycle solver runs in every run. The debug build replays each cut it finds on a fresh Board
//! and checks its own reading of the imports against the Board's at every position, so a run on
//! these cycle shapes fails when the solver would claim a cut the Board does not confirm.

mod support;

use support::{json, rules, write};
use tempfile::TempDir;

fn repo(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    for (path, text) in files {
        write(td.path(), path, text);
    }
    td
}

const HELPERS: &[(&str, &str)] = &[
    (
        "src/host.ts",
        "import { stopLeft } from './left-running'\n\nexport function cardOf(id: string) {\n  return { id }\n}\n\
         export function run(id: string) {\n  stopLeft(id)\n  return cardOf(id)\n}\n",
    ),
    (
        "src/left-running.ts",
        "import { cardOf } from './host'\n\nexport function stopLeft(id: string) {\n  return cardOf(id)\n}\n\
         export function sweep(ids: string[]) {\n  return ids.map(stopLeft)\n}\n",
    ),
];

const BARREL: &[(&str, &str)] = &[
    ("src/index.ts", "export { A } from './a'\nexport { B } from './b'\n"),
    ("src/a.ts", "export function A() {\n  return 'a'\n}\n"),
    ("src/b.ts", "import { A } from './index'\n\nexport function B() {\n  return A() + 'b'\n}\n"),
];

const LOAD_ORDER: &[(&str, &str)] = &[
    (
        "src/g.ts",
        "import { format } from './x'\n\nexport let count = 0\nexport const registry = new Map<string, string>()\n\
         export function show(key: string) {\n  count += 1\n  return format(registry.get(key) ?? '')\n}\n",
    ),
    (
        "src/x.ts",
        "import { count, registry } from './g'\n\nexport const entry = registry.set('a', String(count))\nexport function format(value: string) {\n  return `[${value}]`\n}\n",
    ),
];

const KNOT: &[(&str, &str)] = &[
    ("src/a.ts", "import { b } from './b'\n\nexport function a(n: number): number {\n  return n > 0 ? b(n - 1) : 0\n}\n"),
    ("src/b.ts", "import { a } from './a'\n\nexport function b(n: number): number {\n  return n > 0 ? a(n - 1) : 1\n}\n"),
];

const PACKAGES: &[(&str, &str)] = &[
    ("packages/api/package.json", "{\"name\":\"api\",\"main\":\"index.ts\"}\n"),
    ("packages/api/index.ts", "import { ui } from '../ui/index'\n\nexport const api = () => ui()\n"),
    ("packages/ui/package.json", "{\"name\":\"ui\",\"main\":\"index.ts\"}\n"),
    ("packages/ui/index.ts", "import { api } from '../api/index'\n\nexport const ui = () => 1\nexport const back = () => api()\n"),
];

#[test]
fn every_cut_holds_on_a_fresh_board() {
    for (shape, files) in [("helpers", HELPERS), ("barrel", BARREL), ("load order", LOAD_ORDER), ("knot", KNOT), ("packages", PACKAGES)] {
        let td = repo(files);
        let (code, report) = json(td.path(), &["--only", "module-cycle", "--only", "package-cycle", "--fail-on", "none"]);
        assert_eq!(code, 0, "{shape}: {report}");
        assert!(rules(&report).iter().any(|r| r == "module-cycle"), "{shape}: {report}");
    }
}
