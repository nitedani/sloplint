//! The search and the blunder filter on hand-built programs, fed moves by generators written here:
//! a cycle cut that makes a split legal, each blunder, the order and its lines. The crate has no
//! library target, so its modules are mounted here as they are in `src/main.rs`.
#![allow(dead_code, reason = "the binary's entry points are not called from here")]

#[path = "../src/cli.rs"]
mod cli;
#[path = "../src/closure.rs"]
mod closure;
#[path = "../src/config.rs"]
mod config;
#[path = "../src/correspondence.rs"]
mod correspondence;
#[path = "../src/diff.rs"]
mod diff;
#[path = "../src/finding.rs"]
mod finding;
#[path = "../src/flow/mod.rs"]
mod flow;
#[path = "../src/front/mod.rs"]
mod front;
#[path = "../src/gate.rs"]
mod gate;
#[path = "../src/graph.rs"]
mod graph;
#[path = "../src/history.rs"]
mod history;
#[path = "../src/impact.rs"]
mod impact;
#[path = "../src/markdown.rs"]
mod markdown;
#[path = "../src/model.rs"]
mod model;
#[path = "../src/output.rs"]
mod output;
#[path = "../src/plan/mod.rs"]
mod plan;
#[path = "../src/program/mod.rs"]
mod program;
#[path = "../src/rules/mod.rs"]
mod rules;
#[path = "../src/snapshot.rs"]
mod snapshot;
#[path = "../src/targets.rs"]
mod targets;
#[path = "../src/update.rs"]
mod update;
#[path = "../src/view.rs"]
mod view;
#[path = "../src/workspace.rs"]
mod workspace;

use config::{Filters, Policy};
use diff::Reported;
use finding::Span;
use model::{Coverage, DeclId, FileId, Program, RepoPath};
use output::{FileCounts, Format, Report, Sort};
use plan::blunder::{self, Blunder};
use plan::search::{self, Outcome, Position};
use plan::{Board, Edit, Generator, Move, MoveKind, Payoff, PlanCx, Proof, Step, Unproven};
use snapshot::Snapshot;
use targets::{Extents, Targets};

struct Fixture {
    program: Program,
    policy: Policy,
    reported: Vec<Reported>,
    impacts: Vec<u64>,
    targets: Targets,
}

fn fixture(files: &[(&str, &str)]) -> Fixture {
    let snapshot = Snapshot::from_texts(files);
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let analysis = program::analyze(&snapshot, &policy).unwrap();
    let mut reported = diff::full_scan(&analysis.program, analysis.findings, &policy);
    let model = impact::Model::new(&analysis.program);
    view::arrange(&mut reported, Sort::Priority, &model);
    let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
    let targets = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
    Fixture { program: analysis.program, policy, reported, impacts, targets }
}

impl Fixture {
    fn cx(&self) -> PlanCx<'_> {
        PlanCx { program: &self.program, policy: &self.policy, reported: &self.reported, targets: &self.targets }
    }

    fn file(&self, path: &str) -> FileId {
        self.program.file(&RepoPath::new(path)).unwrap()
    }

    fn decl(&self, path: &str, name: &str) -> DeclId {
        let symbols = &self.program.symbols;
        let file = self.file(path);
        (0..symbols.decls.len())
            .find(|&d| symbols.decls[d].0 == file && self.program.files[file].decls[symbols.decls[d].1].names.iter().any(|n| n == name))
            .unwrap()
    }

    /// The first reported finding of `rule`.
    fn finding(&self, rule: &str) -> usize {
        self.reported.iter().position(|r| r.finding.rule.name() == rule).unwrap_or_else(|| panic!("no {rule} finding"))
    }

    /// A new module: the first id after the files.
    fn new_module(&self) -> usize {
        self.program.files.len()
    }

    fn report<'a>(&'a self, plan: &'a plan::Plan) -> Report<'a> {
        Report {
            reported: &self.reported,
            impacts: &self.impacts,
            rank: impact::rank(plan, &self.impacts),
            targets: &self.targets,
            plan,
            program: &self.program,
            inherited: 0,
            head: &self.program.snapshot,
            commit: None,
            repo: "app".to_string(),
            branch: None,
            base: None,
            policy: &self.policy,
            files: FileCounts { analyzed: self.program.files.len(), generated: 0, unparsed: 0, skipped: Vec::new() },
            suppressions: 0,
            suppressions_added: None,
            policy_changed: false,
            coverage: Coverage::default(),
            closures: None,
            mass: None,
            sort: Sort::Priority,
            top: None,
            lane: view::LaneFilter::All,
            summary: false,
            blobs_read: 0,
            blobs_skipped: 0,
        }
    }
}

const PACKAGE: (&str, &str) =
    ("package.json", "{ \"name\": \"app\", \"private\": true, \"type\": \"module\", \"main\": \"src/main.ts\" }\n");

/// `stream.ts` and `react.ts` import each other; `equal` holds a `loose-equality` finding.
fn streams() -> Fixture {
    fixture(&[
        PACKAGE,
        (
            "src/main.ts",
            "import { page, render, version } from './stream'\n\nexport function main() {\n  return [page(), render(), version]\n}\n",
        ),
        (
            "src/stream.ts",
            "import { fromReact } from './react'\n\nexport const isReact = (x: unknown) => typeof x === 'object'\n\n\
             export function render() {\n  return fromReact()\n}\n\nexport function page() {\n  return render()\n}\n\n\
             export function equal(a: unknown, b: unknown) {\n  return a == b\n}\n\nexport const version = 1\n",
        ),
        ("src/react.ts", "import { isReact } from './stream'\n\nexport function fromReact() {\n  return isReact({})\n}\n"),
    ])
}

fn step(text: &str) -> Vec<Step> {
    vec![Step { text: text.to_string(), at: None }]
}

/// Moves `isReact` into `react.ts`, which cuts the cycle, while it still lives in `stream.ts`.
struct Cut;

impl Generator for Cut {
    fn on(&self, board: &Board, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let (stream, react) =
            (program.file(&RepoPath::new("src/stream.ts")).unwrap(), program.file(&RepoPath::new("src/react.ts")).unwrap());
        let is_react = decl_of(program, stream, "isReact");
        if board.home(is_react) != stream {
            return Vec::new();
        }
        let aims = cx.reported.iter().position(|r| r.finding.rule.name() == "module-cycle").into_iter().collect();
        vec![Move {
            kind: MoveKind::BreakCycle,
            edits: vec![Edit::Move { decls: vec![is_react], from: stream, to: react }],
            aims,
            proof: Proof::Acyclic { before: 2, after: 0, searched: 1, exhaustive: true },
            steps: step("move `isReact` from src/stream.ts into src/react.ts"),
            text: None,
        }]
    }
}

/// Splits `render` off `stream.ts` and deletes `equal`; while the cycle stands the new part joins it.
struct Split;

impl Generator for Split {
    fn on(&self, board: &Board, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let stream = program.file(&RepoPath::new("src/stream.ts")).unwrap();
        let (render, equal) = (decl_of(program, stream, "render"), decl_of(program, stream, "equal"));
        if board.home(render) != stream {
            return Vec::new();
        }
        let aims = ["module-cycle", "loose-equality"]
            .iter()
            .filter_map(|rule| cx.reported.iter().position(|r| r.finding.rule.name() == *rule))
            .collect();
        vec![Move {
            kind: MoveKind::SplitModule,
            edits: vec![Edit::Move { decls: vec![render], from: stream, to: program.files.len() }, Edit::Delete { decls: vec![equal] }],
            aims,
            proof: Proof::Split { parts: 2, largest_lines: 10, crossing_names: 1 },
            steps: step("split `render` off src/stream.ts and delete `equal`"),
            text: None,
        }]
    }
}

fn decl_of(program: &Program, file: FileId, name: &str) -> DeclId {
    let symbols = &program.symbols;
    (0..symbols.decls.len())
        .find(|&d| symbols.decls[d].0 == file && program.files[file].decls[symbols.decls[d].1].names.iter().any(|n| n == name))
        .unwrap()
}

/// Offers the same moves, whatever the position.
struct Fixed(Vec<Move>);

impl Generator for Fixed {
    fn seeds(&self, _cx: &PlanCx) -> Vec<Move> {
        self.0.clone()
    }
}

fn kinds(plan: &plan::Plan, line: usize) -> Vec<MoveKind> {
    plan.lines[line].moves.iter().map(|&m| plan.moves[m].mv.kind).collect()
}

#[test]
fn cutting_the_cycle_first_makes_the_split_legal() {
    let fx = streams();
    let cx = fx.cx();
    let react_target = fx.targets.of[fx.finding("module-cycle")].unwrap();
    assert_eq!(fx.targets.list[react_target].path.as_str(), "src/react.ts");

    let alone = search::search(Board::new(&fx.program), &cx, &[&Split], Vec::new(), Vec::new());
    assert_eq!(alone.stats.blunders, [(0, Blunder::CycleGrows { before: 2, after: 3 })]);
    assert!(alone.lines.is_empty() && alone.moves.is_empty());
    assert_eq!((alone.best[react_target], alone.blocked[react_target].clone()), (None, Some(Blunder::CycleGrows { before: 2, after: 3 })));

    let plan = search::search(Board::new(&fx.program), &cx, &[&Cut, &Split], Vec::new(), Vec::new());
    assert_eq!(plan.stats.blunders, [(1, Blunder::CycleGrows { before: 2, after: 3 })]);
    assert_eq!(kinds(&plan, 0), [MoveKind::BreakCycle, MoveKind::SplitModule]);
    let line = &plan.lines[0].payoff;
    assert_eq!(
        (line.cyclic_files, line.cleared),
        (-2, [0, 3, 0, 0]),
        "the cut clears P2 module-cycle and leaves 2 files out of cycles; `equal` held a P2 loose-equality and a P2 unused-export"
    );
    assert_eq!(plan.best[react_target], Some(0));
    assert_eq!(plan.moves[0].mv.kind, MoveKind::BreakCycle);
    assert_eq!(plan.stats.positions, 3, "the cut, the split on the start, the split after the cut");
}

#[test]
fn the_plan_prints_by_default_in_text_json_and_html() {
    let fx = streams();
    let cx = fx.cx();
    let plan = search::search(Board::new(&fx.program), &cx, &[&Cut, &Split], Vec::new(), Vec::new());
    let report = fx.report(&plan);
    let text = output::render(Format::Text, &report);
    for line in [
        "== Refactors · 1 group ==\n",
        "\n1. src/react.ts: ",
        "\n   break-cycle: move `isReact` from src/stream.ts into src/react.ts   cycle 2 → 0 files\n",
        "\n      Unlocks: src/react.ts: ",
        "\n        split-module: split `render` off src/stream.ts and delete `equal`   2 parts, largest 10 lines, 1 name shared\n",
        "\nnot offered: 1 would grow a cycle\n",
        "\n   move: break-cycle: move `isReact` from src/stream.ts into src/react.ts   cycle 2 → 0 files\n",
    ] {
        assert!(text.contains(line), "{line:?} in:\n{text}");
    }
    assert!(!text.contains("apply in any order"));
    assert!(text.contains("2 refactors selected · 3 findings resolved"), "{text}");
    assert_eq!(text.matches("split `render` off src/stream.ts").count(), 1, "each move once in the plan: {text}");
    assert!(text.find("== Refactors").unwrap() < text.find("== Shape").unwrap(), "{text}");

    let json: serde_json::Value = serde_json::from_str(&output::render(Format::Json, &report)).unwrap();
    assert_eq!(json["schema"], 6);
    assert_eq!(json["moves"][0]["kind"], "break-cycle");
    assert_eq!(json["moves"][1]["clears"].as_array().unwrap().len(), 2);
    assert_eq!(json["plan"]["lines"][0]["moves"], serde_json::json!([0, 1]));
    assert_eq!(json["plan"]["lines"][0]["payoff"]["cyclic_files"], -2);
    assert_eq!(
        json["plan"]["stats"],
        serde_json::json!({ "positions": 3, "blunders": 1, "rejected": { "cycle-grows": 1 }, "capped": false })
    );
    let react = json["targets"].as_array().unwrap().iter().find(|t| t["path"] == "src/react.ts").unwrap();
    assert_eq!(react["move"], 0);
    assert_eq!(json["plan"]["dag"]["nodes"][1]["requires"], serde_json::json!([0]));
    assert_eq!(json["plan"]["groups"][0][1]["relation"], "then");

    let html = output::render(Format::Html, &report);
    for part in ["<section id=\"plan\">", "<b>break-cycle</b>", "<b>split-module</b>", "<h3>Move</h3>"] {
        assert!(html.contains(part), "{part}");
    }
}

#[test]
fn a_target_whose_only_candidate_is_a_blunder_says_why() {
    let fx = streams();
    let plan = search::search(Board::new(&fx.program), &fx.cx(), &[&Split], Vec::new(), Vec::new());
    let report = fx.report(&plan);
    let text = output::render(Format::Text, &report);
    assert!(text.contains("\n   move: none yet: it would grow a runtime cycle from 2 to 3 files\n"), "{text}");
    assert!(text.starts_with("not offered: 1 would grow a cycle\n") && !text.contains("== Refactors"), "{text}");
    let json: serde_json::Value = serde_json::from_str(&output::render(Format::Json, &report)).unwrap();
    let react = json["targets"].as_array().unwrap().iter().find(|t| t["path"] == "src/react.ts").unwrap();
    assert_eq!(react["move"]["blocked_by"]["kind"], "cycle-grows");
}

/// The candidate's position and an outcome that clears one finding, so only the check under test can fire.
fn checked(fx: &Fixture, candidate: &Move) -> Option<Blunder> {
    let before = Position::new(Board::new(&fx.program));
    let after = before.after(candidate);
    blunder::check(&before, &after, candidate, &Outcome { clears: vec![0], ..Outcome::default() }, &fx.cx())
}

fn moving(decls: Vec<DeclId>, from: usize, to: usize, kind: MoveKind) -> Move {
    Move { kind, edits: vec![Edit::Move { decls, from, to }], aims: Vec::new(), proof: Proof::OrderKept, steps: Vec::new(), text: None }
}

#[test]
fn code_that_runs_at_load_and_is_read_at_load_elsewhere_stays() {
    let fx = fixture(&[
        PACKAGE,
        ("src/main.ts", "import { size, label } from './b'\n\nexport function main() {\n  return [size, label]\n}\n"),
        ("src/a.ts", "export const registry = new Map<string, number>()\nexport const name = 'a'\n"),
        ("src/b.ts", "import { registry, name } from './a'\n\nexport const size = registry.size\nexport const label = name\n"),
    ]);
    let (a, part) = (fx.file("src/a.ts"), fx.new_module());
    let registry = moving(vec![fx.decl("src/a.ts", "registry")], a, part, MoveKind::Extract);
    assert_eq!(checked(&fx, &registry), Some(Blunder::LoadOrder { name: "registry".to_string() }));
    let inert = moving(vec![fx.decl("src/a.ts", "name")], a, part, MoveKind::Extract);
    assert_eq!(checked(&fx, &inert), None);
}

#[test]
fn an_entry_point_gains_no_export() {
    let fx = fixture(&[
        PACKAGE,
        (
            "src/main.ts",
            "import { util } from './util'\n\nfunction helper() {\n  return util()\n}\n\nexport function main() {\n  return helper()\n}\n",
        ),
        ("src/util.ts", "export function util() {\n  return 1\n}\n\nexport function spare() {\n  return 2\n}\n"),
    ]);
    let (main, util, part) = (fx.file("src/main.ts"), fx.file("src/util.ts"), fx.new_module());
    let into_root = moving(vec![fx.decl("src/util.ts", "spare")], util, main, MoveKind::Extract);
    assert_eq!(checked(&fx, &into_root), Some(Blunder::Widens { name: "spare".to_string() }));
    let out_of_root = moving(vec![fx.decl("src/main.ts", "main")], main, part, MoveKind::Extract);
    assert_eq!(checked(&fx, &out_of_root), Some(Blunder::Widens { name: "helper".to_string() }));
    let elsewhere = moving(vec![fx.decl("src/util.ts", "spare")], util, part, MoveKind::Extract);
    assert_eq!(checked(&fx, &elsewhere), None);
}

#[test]
fn moving_code_that_clears_nothing_is_a_blunder() {
    let fx = streams();
    let (stream, part) = (fx.file("src/stream.ts"), fx.new_module());
    let candidate = moving(vec![fx.decl("src/stream.ts", "equal")], stream, part, MoveKind::Extract);
    let before = Position::new(Board::new(&fx.program));
    let after = before.after(&candidate);
    let nothing = Outcome::default();
    assert_eq!(blunder::check(&before, &after, &candidate, &nothing, &fx.cx()), Some(Blunder::OnlyMoves));
    let cut = Outcome { payoff: Payoff { cyclic_files: -2, ..Payoff::default() }, ..Outcome::default() };
    assert_eq!(blunder::check(&before, &after, &candidate, &cut, &fx.cx()), None);
    let worse = Outcome { worse: Some("god-module"), ..cut };
    assert_eq!(blunder::check(&before, &after, &candidate, &worse, &fx.cx()), Some(Blunder::RuleWorsens { rule: "god-module" }));
}

#[test]
fn a_split_whose_parts_only_its_siblings_import_is_a_satellite() {
    let fx = fixture(&[
        PACKAGE,
        ("src/main.ts", "import { run, shared } from './big'\n\nexport function main() {\n  return [run(), shared()]\n}\n"),
        (
            "src/big.ts",
            "function inner() {\n  return 1\n}\n\nexport function run() {\n  return inner()\n}\n\nexport function shared() {\n  return 2\n}\n",
        ),
    ]);
    let (big, part) = (fx.file("src/big.ts"), fx.new_module());
    let satellite = moving(vec![fx.decl("src/big.ts", "inner")], big, part, MoveKind::SplitModule);
    assert_eq!(checked(&fx, &satellite), Some(Blunder::Satellite));
    let used = moving(vec![fx.decl("src/big.ts", "shared")], big, part, MoveKind::SplitModule);
    assert_eq!(checked(&fx, &used), None);
}

#[test]
fn a_rewrite_uses_only_what_the_tsconfig_targets() {
    let rewrite = |fx: &Fixture| Move {
        kind: MoveKind::ReplaceChunk,
        edits: vec![Edit::Rewrite {
            file: fx.file("src/main.ts"),
            span: Span::default(),
            text: "items.findLast((x) => x > 1)".to_string(),
        }],
        aims: Vec::new(),
        proof: Proof::OrderKept,
        steps: Vec::new(),
        text: None,
    };
    let main = ("src/main.ts", "export function main(items: number[]) {\n  return items.filter((x) => x > 1).at(-1)\n}\n");
    let old = fixture(&[
        PACKAGE,
        main,
        ("tsconfig.json", "{ \"extends\": \"./tsconfig.base.json\" }\n"),
        ("tsconfig.base.json", "{ \"compilerOptions\": { \"target\": \"ES2020\" } }\n"),
    ]);
    assert_eq!(checked(&old, &rewrite(&old)), Some(Blunder::Environment { api: "Array.prototype.findLast" }));
    let lib = fixture(&[
        PACKAGE,
        main,
        ("tsconfig.json", "{ \"compilerOptions\": { \"target\": \"ES2020\", \"lib\": [\"ES2023\", \"DOM\"] } }\n"),
    ]);
    assert_eq!(checked(&lib, &rewrite(&lib)), None);
    let unknown = fixture(&[PACKAGE, main]);
    assert_eq!(checked(&unknown, &rewrite(&unknown)), None);
}

#[test]
fn a_rewrite_that_adds_a_throw_is_a_blunder() {
    let text = "export function main(items: number[]) {\n  return items.filter((x) => x > 1).at(-1)\n}\n";
    let fx = fixture(&[PACKAGE, ("src/main.ts", text)]);
    let old = "items.filter((x) => x > 1).at(-1)";
    let start = text.find(old).unwrap() as u32;
    let span = Span { start, end: start + old.len() as u32, line: 2, column: 10 };
    let rewrite = |new: &str| Move {
        kind: MoveKind::ReplaceChunk,
        edits: vec![Edit::Rewrite { file: fx.file("src/main.ts"), span, text: new.to_string() }],
        aims: Vec::new(),
        proof: Proof::OrderKept,
        steps: Vec::new(),
        text: None,
    };
    let throws = rewrite("items.findLast((x) => { if (Number.isNaN(x)) throw new RangeError('NaN'); return x > 1 })");
    assert_eq!(checked(&fx, &throws), Some(Blunder::BehaviorChanged { name: "main".to_string(), what: "throws" }));
    assert_eq!(checked(&fx, &rewrite("items.findLast((x) => x > 1)")), None);
}

const P2: &str = "export function p2(a: unknown, b: unknown) {\n  return a == b\n}\n";
const P3: &str = "export function p3(c: boolean, d: boolean) {\n  return c ? (d ? 1 : 2) : 3\n}\n";
const P4: &str = "export function p4() {\n  console.log('x')\n}\n";
const USES: (&str, &str) =
    ("src/main.ts", "import { p2, p3, p4 } from './checks'\n\nexport function main() {\n  return [p2(1, 2), p3(true, false), p4()]\n}\n");

/// Three functions in `checks.ts`, each holding a finding of one priority: P2, P3 and P4.
fn checks() -> Fixture {
    fixture(&[PACKAGE, USES, ("src/checks.ts", &[P2, P3, P4].join("\n"))])
}

/// The same functions, each in a file of its own, re-exported by `checks.ts`.
fn apart() -> Fixture {
    let barrel = "export { p2 } from './p2'\nexport { p3 } from './p3'\nexport { p4 } from './p4'\n";
    fixture(&[PACKAGE, USES, ("src/checks.ts", barrel), ("src/p2.ts", P2), ("src/p3.ts", P3), ("src/p4.ts", P4)])
}

/// Deletes the named functions, wherever they are declared.
fn delete(fx: &Fixture, names: &[&str]) -> Move {
    let symbols = &fx.program.symbols;
    let named = |n: &&str| {
        (0..symbols.decls.len()).find(|&d| fx.program.files[symbols.decls[d].0].decls[symbols.decls[d].1].names.iter().any(|x| x == n))
    };
    Move {
        kind: MoveKind::Delete,
        edits: vec![Edit::Delete { decls: names.iter().filter_map(named).collect() }],
        aims: Vec::new(),
        proof: Proof::Demand { sites: 0 },
        steps: step(&format!("delete {}", names.join(", "))),
        text: None,
    }
}

#[test]
fn benefit_orders_before_cost() {
    let cheap = Payoff { cleared: [0, 0, 1, 0], ..Payoff::default() };
    let mut dear = Payoff { cleared: [0, 1, 0, 0], ..Payoff::default() };
    dear.cost.files_edited = 40;
    dear.cost.inverted = 3;
    assert_eq!(search::compare(&dear, &cheap), std::cmp::Ordering::Less);
    assert_eq!(search::beats_on(&dear, &cheap), Some("findings cleared at P2"));
    assert_eq!(search::beats_on(&cheap, &dear), None);
    let mut cheaper = cheap.clone();
    cheaper.cost.callers = 0;
    let mut costlier = cheap.clone();
    costlier.cost.callers = 2;
    assert_eq!(search::beats_on(&cheaper, &costlier), Some("callers edited"));
}

#[test]
fn lines_rank_by_priority_and_name_what_each_beats_the_next_on() {
    let fx = apart();
    let moves = vec![delete(&fx, &["p4"]), delete(&fx, &["p2"]), delete(&fx, &["p3"])];
    let plan = search::search(Board::new(&fx.program), &fx.cx(), &[&Fixed(moves)], Vec::new(), Vec::new());
    let cleared: Vec<[u32; 4]> = plan.lines.iter().map(|l| l.payoff.cleared).collect();
    assert_eq!(cleared, [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], "deletes in three files do not interact: three lines of one move");
    let beats: Vec<Option<&str>> = plan.lines.iter().map(|l| l.beats_next_on).collect();
    assert_eq!(beats, [Some("findings cleared at P2"), Some("findings cleared at P3"), None]);
    assert_eq!(plan.stats.positions, 3);
}

#[test]
fn moves_in_one_module_combine_and_each_position_is_evaluated_once() {
    let fx = checks();
    let moves = vec![delete(&fx, &["p4"]), delete(&fx, &["p2"]), delete(&fx, &["p3"])];
    let plan = search::search(Board::new(&fx.program), &fx.cx(), &[&Fixed(moves)], Vec::new(), Vec::new());
    assert_eq!(plan.lines.len(), 1, "every other line is part of the line of all three");
    assert_eq!((plan.lines[0].moves.len(), plan.lines[0].payoff.cleared), (3, [0, 1, 1, 1]));
    assert_eq!(plan.stats.positions, 7, "3 single deletes, 3 pairs and 1 triple, each once whatever the order");
}

#[test]
fn a_move_another_beats_on_every_dimension_is_dropped() {
    let fx = checks();
    let moves = vec![delete(&fx, &["p2"]), delete(&fx, &["p2", "p4"])];
    let plan = search::search(Board::new(&fx.program), &fx.cx(), &[&Fixed(moves)], Vec::new(), Vec::new());
    assert_eq!(plan.moves.len(), 2, "moves aimed at no finding share no target, so neither is compared");

    let fx = streams();
    let cycle = fx.finding("module-cycle");
    let aimed = |decls: Vec<DeclId>| Move { aims: vec![cycle], ..delete_in(decls) };
    let (equal, version) = (fx.decl("src/stream.ts", "equal"), fx.decl("src/stream.ts", "version"));
    let moves = vec![aimed(vec![equal]), aimed(vec![equal, version])];
    let plan = search::search(Board::new(&fx.program), &fx.cx(), &[&Fixed(moves)], Vec::new(), Vec::new());
    let edits: Vec<&[Edit]> = plan.moves.iter().map(|m| &m.mv.edits[..]).collect();
    assert_eq!(
        edits,
        [&[Edit::Delete { decls: vec![equal] }]],
        "deleting `version` too clears nothing more and edits `main`: the smaller delete dominates it"
    );
    assert_eq!(plan.lines.len(), 1, "a second move that gains nothing extends no line");
}

fn delete_in(decls: Vec<DeclId>) -> Move {
    Move {
        kind: MoveKind::Delete,
        edits: vec![Edit::Delete { decls }],
        aims: Vec::new(),
        proof: Proof::Demand { sites: 0 },
        steps: Vec::new(),
        text: None,
    }
}

#[test]
fn the_shipped_generators_run_through_plan_run() {
    let fx = streams();
    let (_, raw) = program::build(&fx.program.snapshot, &fx.policy).unwrap();
    let plan = plan::run(&fx.program, &fx.policy, &fx.reported, &fx.targets, raw);
    assert_eq!((plan.best.len(), plan.blocked.len()), (fx.targets.list.len(), fx.targets.list.len()));
    assert!(plan.lines.iter().flat_map(|l| &l.moves).chain(plan.best.iter().flatten()).all(|&m| m < plan.moves.len()));
}

/// A flow finding's trace: a numbered note per step in text, `trace` in JSON, `codeFlows` in SARIF
/// and an ordered list in HTML; a finding without one renders as before.
#[test]
fn a_trace_prints_in_every_format_and_only_when_present() {
    let mut fx = fixture(&[PACKAGE, ("src/main.ts", "export function main(a: unknown, b: unknown) {\n  return a == b\n}\n")]);
    let plan = plan::Plan::default();
    let before = output::render(Format::Text, &fx.report(&plan));
    assert!(!before.contains("= trace"), "{before}");
    let json: serde_json::Value = serde_json::from_str(&output::render(Format::Json, &fx.report(&plan))).unwrap();
    assert!(json["findings"].as_array().unwrap().iter().all(|f| f.get("trace").is_none()), "{json}");

    let i = fx.finding("loose-equality");
    let step = |line, note: &str| finding::TraceStep {
        path: RepoPath::new("src/main.ts"),
        span: Span { start: 0, end: 0, line, column: 3 },
        note: note.to_string(),
    };
    fx.reported[i].finding.trace = vec![step(1, "`a` enters"), step(2, "compared loosely")];
    let report = fx.report(&plan);
    let text = output::render(Format::Text, &report);
    assert!(text.contains("   = trace 1: src/main.ts:1:3: `a` enters\n   = trace 2: src/main.ts:2:3: compared loosely\n"), "{text}");

    let json: serde_json::Value = serde_json::from_str(&output::render(Format::Json, &report)).unwrap();
    let found = json["findings"].as_array().unwrap().iter().find(|f| f["rule"] == "loose-equality").unwrap();
    assert_eq!(found["trace"][1]["note"], "compared loosely");
    assert_eq!(found["trace"][1]["span"]["line"], 2);

    let sarif: serde_json::Value = serde_json::from_str(&output::render(Format::Sarif, &report)).unwrap();
    let result = sarif["runs"][0]["results"].as_array().unwrap().iter().find(|r| r["ruleId"] == "loose-equality").unwrap();
    let steps = &result["codeFlows"][0]["threadFlows"][0]["locations"];
    assert_eq!(steps.as_array().unwrap().len(), 2);
    assert_eq!(steps[0]["location"]["message"]["text"], "`a` enters");
    assert_eq!(steps[1]["location"]["physicalLocation"]["region"]["startLine"], 2);

    let html = output::render(Format::Html, &report);
    assert!(html.contains(r#"[["src/main.ts",1,"`a` enters","export function main(a: unknown, b: unknown) {"],["src/main.ts",2,"compared loosely","  return a == b"]]"#), "{html}");
}

/// Moves aimed at the finding of `rule`.
fn aimed(fx: &Fixture, rule: &str, mv: Move) -> Move {
    Move { aims: vec![fx.finding(rule)], ..mv }
}

#[test]
fn a_candidate_without_edits_or_gain_is_advice_never_a_move() {
    let fx = checks();
    let (main, checks) = (fx.file("src/main.ts"), fx.file("src/checks.ts"));
    let edit_less = Move { edits: Vec::new(), steps: step("remove the parameter `b`"), ..delete(&fx, &["p2"]) };
    let rewrite = |file, start, end| Edit::Rewrite { file, span: Span { start, end, line: 1, column: 1 }, text: String::new() };
    // Rewriting the first `import` keyword clears no finding.
    let no_gain = Move { kind: MoveKind::ReplaceChunk, edits: vec![rewrite(main, 0, 6)], ..delete(&fx, &[]) };
    let gains = delete(&fx, &["p2"]);
    let moves = vec![edit_less.clone(), no_gain, gains, Move { edits: vec![rewrite(checks, 0, 0)], ..edit_less }];
    let plan = search::search(Board::new(&fx.program), &fx.cx(), &[&Fixed(moves)], Vec::new(), Vec::new());
    let advice: Vec<(MoveKind, Unproven)> = plan.advice.iter().map(|a| (a.kind, a.unproven)).collect();
    assert_eq!(
        advice,
        [(MoveKind::Delete, Unproven::NoEdits), (MoveKind::ReplaceChunk, Unproven::NoGain), (MoveKind::Delete, Unproven::NoGain)]
    );
    assert_eq!(plan.advice[0].steps[0].text, "remove the parameter `b`");
    let moved: Vec<&[Edit]> = plan.moves.iter().map(|m| &m.mv.edits[..]).collect();
    assert_eq!(moved, [&delete(&fx, &["p2"]).edits[..]], "only the delete gains, alone and as the end of every line");
    assert!(plan.lines.iter().all(|l| l.moves == [0]), "{:?}", plan.lines);
    assert_eq!(plan.stats.positions, 4, "the three with edits on the start, and the rewrite of `checks.ts` after the delete there");
}

/// `other.ts` holds `same`, an export nothing imports with a loose equality: deleting it is
/// independent of anything done to the cycle between `stream.ts` and `react.ts`.
fn streams_and_other() -> Fixture {
    let mut files: Vec<(&str, &str)> = vec![
        PACKAGE,
        (
            "src/main.ts",
            "import { page, render, version } from './stream'\nimport { used } from './other'\n\n\
             export function main() {\n  return [page(), render(), version, used()]\n}\n",
        ),
        ("src/other.ts", "export function used() {\n  return 1\n}\n\nexport function same(a: unknown, b: unknown) {\n  return a == b\n}\n"),
    ];
    let fx = streams();
    let stream: Vec<(String, String)> = ["src/stream.ts", "src/react.ts"]
        .iter()
        .map(|p| (p.to_string(), fx.program.snapshot.text(&RepoPath::new(*p)).unwrap().to_string()))
        .collect();
    files.extend(stream.iter().map(|(p, t)| (p.as_str(), t.as_str())));
    fixture(&files)
}

/// The DAG's edges as `(kind, from, to)` by move kind, each pair once.
fn edges(plan: &plan::Plan) -> Vec<(&'static str, MoveKind, MoveKind)> {
    let kind = |n: usize| plan.moves[plan.dag.nodes[n].move_index].mv.kind;
    let mut out = Vec::new();
    for node in &plan.dag.nodes {
        out.extend(node.requires.iter().map(|&r| ("requires", kind(r), kind(node.id))));
        out.extend(node.conflicts.iter().filter(|&&c| c > node.id).map(|&c| ("conflicts", kind(node.id), kind(c))));
    }
    out
}

#[test]
fn a_chain_and_an_independent_move_make_one_edge_and_compose_without_regressions() {
    let fx = streams_and_other();
    let cx = fx.cx();
    let same = Fixed(vec![aimed(&fx, "unused-export", delete(&fx, &["same"]))]);
    let plan = search::search(Board::new(&fx.program), &cx, &[&Cut, &Split, &same], Vec::new(), Vec::new());
    assert_eq!(edges(&plan), [("requires", MoveKind::BreakCycle, MoveKind::SplitModule)]);
    let node_of = |kind: MoveKind| plan.dag.nodes.iter().position(|n| plan.moves[n.move_index].mv.kind == kind).unwrap();
    let (cut, split, delete) = (node_of(MoveKind::BreakCycle), node_of(MoveKind::SplitModule), node_of(MoveKind::Delete));
    assert_eq!(plan.dag.nodes[cut].unlocks, [split]);
    assert!(plan.dag.nodes[delete].footprint.files.is_disjoint(&plan.dag.nodes[cut].footprint.files));
    let mut roots = plan.dag.roots.clone();
    roots.sort();
    let mut expected = vec![cut, delete];
    expected.sort();
    assert_eq!(roots, expected);

    let end = &plan.endstate;
    assert!(end.excluded_for_regression.is_empty(), "{:?}", end.excluded_for_regression);
    assert_eq!(end.included.len(), 3);
    assert!(end.verified_zero_regressions && !end.greedy_fallback);
    assert_eq!((end.cyclic_files_before, end.cyclic_files_after), (2, 0));
    let mut first_wave = plan.dag.waves[0].clone();
    first_wave.sort();
    assert_eq!((first_wave, &plan.dag.waves[1..]), (expected, &[vec![split]][..]));
}

/// Inverts `fromReact`'s use of `isReact`: another way to cut the cycle, which moves nothing and
/// costs an inversion.
struct Invert;

impl Generator for Invert {
    fn on(&self, board: &Board, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let (stream, react) =
            (program.file(&RepoPath::new("src/stream.ts")).unwrap(), program.file(&RepoPath::new("src/react.ts")).unwrap());
        let (user, target) = (decl_of(program, react, "fromReact"), decl_of(program, stream, "isReact"));
        if board.edits().iter().any(|e| matches!(e, Edit::Invert { .. })) {
            return Vec::new();
        }
        let aims = cx.reported.iter().position(|r| r.finding.rule.name() == "module-cycle").into_iter().collect();
        vec![Move {
            kind: MoveKind::BreakCycle,
            edits: vec![Edit::Invert { user, target }],
            aims,
            proof: Proof::Acyclic { before: 2, after: 0, searched: 1, exhaustive: true },
            steps: step("pass `isReact` to `fromReact` instead of importing it"),
            text: None,
        }]
    }
}

#[test]
fn two_cuts_of_one_cycle_conflict_and_print_as_one_line() {
    let fx = streams();
    let plan = search::search(Board::new(&fx.program), &fx.cx(), &[&Cut, &Split, &Invert], Vec::new(), Vec::new());
    let node = |edit: fn(&Edit) -> bool| plan.dag.nodes.iter().position(|n| plan.moves[n.move_index].mv.edits.iter().any(edit)).unwrap();
    let cut = node(|e| matches!(e, Edit::Move { .. }) && !matches!(e, Edit::Move { to, .. } if *to >= 3));
    let invert = node(|e| matches!(e, Edit::Invert { .. }));
    let split = node(|e| matches!(e, Edit::Delete { .. }));
    assert_eq!(plan.lines.len(), 1, "the inversion solves the same problem: an alternative, not a second line");
    assert_eq!(
        plan.lines[0].moves.iter().map(|&m| plan.moves[m].mv.kind).collect::<Vec<_>>(),
        [MoveKind::BreakCycle, MoveKind::SplitModule]
    );
    assert_eq!(plan.moves[plan.lines[0].moves[0]].mv.edits, plan.moves[plan.dag.nodes[cut].move_index].mv.edits);
    assert_eq!(plan.dag.nodes[cut].conflicts, [invert]);
    let mut requires = plan.dag.nodes[split].requires.clone();
    requires.sort();
    let mut either = vec![cut, invert];
    either.sort();
    assert_eq!(requires, either, "either cut makes the split legal");
    assert_eq!(plan.endstate.included, [cut, split], "the cut costs no inversion");
}

/// `q.ts` and `s.ts` each take a function the other uses: each move alone is legal, together
/// they close a cycle the pairwise check cannot see, since their footprints share nothing.
fn crossing() -> Fixture {
    fixture(&[
        PACKAGE,
        (
            "src/main.ts",
            "import { p } from './p'\nimport { q } from './q'\nimport { r } from './r'\nimport { s } from './s'\n\n\
             export function main() {\n  return [p(), q(), r(), s()]\n}\n",
        ),
        (
            "src/p.ts",
            "export function p() {\n  return 1\n}\n\nexport function x() {\n  return 2\n}\n\nexport function deadP() {\n  return 3\n}\n",
        ),
        (
            "src/r.ts",
            "export function r() {\n  return 1\n}\n\nexport function y() {\n  return 2\n}\n\nexport function deadR() {\n  return 3\n}\n",
        ),
        ("src/q.ts", "import { y } from './r'\n\nexport function q() {\n  return y()\n}\n"),
        ("src/s.ts", "import { x } from './p'\n\nexport function s() {\n  return x()\n}\n"),
    ])
}

#[test]
fn a_combination_that_closes_a_cycle_is_cut_from_the_end_state() {
    let fx = crossing();
    let (p, q, r, s) = (fx.file("src/p.ts"), fx.file("src/q.ts"), fx.file("src/r.ts"), fx.file("src/s.ts"));
    let unused =
        |path: &str| fx.reported.iter().position(|f| f.finding.rule.name() == "unused-export" && f.finding.path.as_str() == path).unwrap();
    let tidy = |decl: &str, from, to, dead: &str| Move {
        kind: MoveKind::Extract,
        edits: vec![
            Edit::Move { decls: vec![fx.decl(if from == p { "src/p.ts" } else { "src/r.ts" }, decl)], from, to },
            Edit::Delete { decls: vec![fx.decl(if from == p { "src/p.ts" } else { "src/r.ts" }, dead)] },
        ],
        aims: vec![unused(if from == p { "src/p.ts" } else { "src/r.ts" })],
        proof: Proof::OrderKept,
        steps: step(&format!("move `{decl}` and delete `{dead}`")),
        text: None,
    };
    let moves = vec![tidy("x", p, q, "deadP"), tidy("y", r, s, "deadR")];
    let plan = search::search(Board::new(&fx.program), &fx.cx(), &[&Fixed(moves)], Vec::new(), Vec::new());
    assert_eq!(plan.moves.len(), 2, "each is legal and gains alone");
    assert!(edges(&plan).is_empty(), "disjoint footprints: independent");
    let end = &plan.endstate;
    assert_eq!(end.included.len(), 1);
    assert_eq!(end.excluded_for_regression.len(), 1);
    assert!(end.excluded_for_regression[0].1.contains("grow a runtime cycle"), "{:?}", end.excluded_for_regression);
    assert!(end.verified_zero_regressions);
    assert_eq!((end.cyclic_files_before, end.cyclic_files_after, end.findings_cured), (0, 0, 1));
}
