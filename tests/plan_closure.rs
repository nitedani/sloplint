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
#[path = "../src/study/mod.rs"]
mod study;
#[path = "../src/targets.rs"]
mod targets;
#[path = "../src/update.rs"]
mod update;
#[path = "../src/view.rs"]
mod view;
#[path = "../src/workspace.rs"]
mod workspace;

use impact::{CauseSet, Effects, score};
use plan::dag::{Conflict, DagNode, RefactorDag};
use plan::{Board, Cost, Edit, Move, MoveKind, Payoff, PlanCx, Proof, Scored, dag, endstate, search};
use std::collections::{BTreeMap, BTreeSet};

fn proposals(n: usize) -> (RefactorDag, Vec<Scored>) {
    let nodes = (0..n).map(|id| DagNode { id, move_index: id, ..Default::default() }).collect();
    let moves = (0..n)
        .map(|i| {
            let mv = Move { kind: MoveKind::Delete, edits: vec![], aims: vec![i], proof: Proof::OrderKept, steps: vec![], text: None };
            let causes = CauseSet {
                band: 10,
                value: (i + 1) as u64,
                count: 1,
                source: format!("{i:04}"),
                weights: BTreeMap::from([(i, (i + 1) as u64)]),
            };
            let payoff = Payoff { causes, ..Default::default() };
            Scored { mv, payoff, clears: vec![i], carries: vec![], touches: vec![], explanation: String::new() }
        })
        .collect();
    (RefactorDag { nodes, ..Default::default() }, moves)
}

#[test]
fn closure_five_prerequisites_and_disjunctive_minimal_terms() {
    let (mut d, m) = proposals(9);
    d.record(BTreeMap::from([
        (3, vec![vec![0, 1], vec![2], vec![2, 1], vec![1, 0]]),
        (4, vec![vec![3]]),
        (5, vec![vec![4]]),
        (6, vec![vec![5]]),
        (7, vec![vec![6]]),
        (8, vec![vec![7]]),
    ]));
    let witnessed = dag::prove_terms(&[vec![0, 1, 2]], |term| (term.contains(&0) && term.contains(&1)) || term.contains(&2));
    assert_eq!(witnessed, [vec![2], vec![0, 1]]);
    assert_eq!(d.nodes[3].requirements, witnessed);
    for bits in 0..8 {
        let set = (0..3).filter(|i| bits & (1 << i) != 0).collect();
        assert_eq!(d.nodes[3].ready(&set), bits & 3 == 3 || bits & 4 != 0);
    }
    d.nodes[0].benefits_after.push(8);
    let all = endstate::select(&d, &m);
    assert_eq!(all.len(), 9);
    assert_eq!(d.layers(&all), [vec![0, 1, 2], vec![3], vec![4], vec![5], vec![6], vec![7], vec![8]]);
    d.nodes[3].requirements = vec![vec![8]];
    assert_eq!(endstate::select(&d, &m), [0, 1, 2]);
}

#[test]
fn closure_three_way_conflict_and_repair() {
    let (mut d, m) = proposals(4);
    let f = Conflict { all: vec![0, 1, 2], absent: vec![] };
    for omitted in 0..3 {
        assert!(!f.excludes(&(0..3).filter(|i| *i != omitted).collect()));
    }
    assert!(f.excludes(&BTreeSet::from([0, 1, 2])));
    let small = dag::isolate((0..100).collect(), |ids| [3, 20, 99].iter().all(|i| ids.contains(i)));
    assert_eq!(small, [3, 20, 99]);
    d.forbidden.push(f);
    assert_eq!(endstate::select(&d, &m), [1, 2, 3]);
    d.forbidden[0].absent.push(3);
    assert_eq!(endstate::select(&d, &m), [0, 1, 2, 3]);
    d.nodes[3].conflicts.push(2);
    d.nodes[2].conflicts.push(3);
    assert_eq!(endstate::select(&d, &m), [0, 1, 3]);
}

#[test]
fn closure_exhaustive_small_graph_oracle() {
    // Repeat every conflict graph with a second dependency. Node 1 can
    // then use either a later provider or a mix of earlier and later ones.
    check_conflicts(false);
    check_conflicts(true);
}

fn check_conflicts(later: bool) {
    let pairs: Vec<_> = (0..5).flat_map(|i| (i + 1..5).map(move |j| (i, j))).collect();
    for graph in 0..1 << pairs.len() {
        let (mut d, mut m) = proposals(5);
        for (i, s) in m.iter_mut().enumerate() {
            s.payoff.causes.value = 1 << i;
            s.payoff.causes.weights.insert(i, 1 << i);
        }
        for (k, &(a, b)) in pairs.iter().enumerate() {
            if graph & (1 << k) != 0 {
                d.nodes[a].conflicts.push(b);
                d.nodes[b].conflicts.push(a);
            }
        }
        d.record(BTreeMap::from([(4, vec![vec![0, 1], vec![2]])]));
        if later {
            d.record(BTreeMap::from([(1, vec![vec![0, 3], vec![2]])]));
        }
        d.forbidden.push(Conflict { all: vec![1, 2, 3], absent: vec![] });
        let oracle = (0u32..32)
            .filter(|mask| {
                let has = |i: usize| mask & (1u32 << i) != 0;
                (!has(4) || (has(0) && has(1)) || has(2))
                    && (!later || !has(1) || (has(0) && has(3)) || has(2))
                    && !(has(1) && has(2) && has(3))
                    && pairs.iter().enumerate().all(|(k, &(a, b))| graph & (1 << k) == 0 || !(has(a) && has(b)))
            })
            .max()
            .unwrap();
        let actual = endstate::select(&d, &m).iter().fold(0u32, |mask, i| mask | (1 << i));
        assert_eq!(actual, oracle, "conflicts {graph:b}, later providers {later}");
    }
}

#[test]
fn closure_omitting_a_provider_rules_out_its_whole_branch() {
    let (mut d, m) = proposals(64);
    d.nodes[0].conflicts.push(1);
    d.nodes[1].conflicts.push(0);
    // Taking 0 first leaves no possible subset of dependents except the empty one.
    d.record((2..64).map(|id| (id, vec![vec![1]])).collect());
    assert_eq!(endstate::select(&d, &m), (1..64).collect::<Vec<_>>());
}

#[test]
fn closure_one_hundred_independent_and_every_overlapping_pair() {
    let (d, mut m) = proposals(100);
    assert_eq!(endstate::select(&d, &m).len(), 100);
    let s = snapshot::Snapshot::from_texts(&[("a.ts", "const a = 1\n")]);
    let policy = config::Policy::load(&s, &config::Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let a = program::analyze(&s, &policy).unwrap();
    let targets = targets::Targets { list: Vec::new(), of: Vec::new(), health: None };
    let cx = PlanCx { program: &a.program, policy: &policy, reported: &[], targets: &targets, budget: crate::plan::Budget::unlimited() };
    for (i, s) in m.iter_mut().enumerate() {
        s.clears.clear();
        s.mv.aims.clear();
        s.mv.edits = vec![Edit::Rewrite { file: 0, span: finding::Span { start: 10, end: 11, line: 1, column: 11 }, text: i.to_string() }];
    }
    let dag = dag::build(&search::Position::new(Board::new(&a.program)), &m, &cx, &[], &BTreeMap::new());
    assert_eq!(dag.unplayed, 0);
    assert_eq!(dag.nodes.iter().map(|n| n.conflicts.len()).sum::<usize>() / 2, 4950);
    assert_eq!(endstate::select(&dag, &m), [99]);
}

#[test]
fn closure_six_distinct_cycle_solutions() {
    let files:Vec<_>=(0..6).map(|i|{let next=(i+1)%6;(format!("src/m{i}.ts"),format!("import {{ value{next} }} from './m{next}'\nexport const value{i} = {i}\nexport function read{i}() {{ return value{next} }}\n"))}).collect();
    let texts: Vec<_> = files.iter().map(|(p, s)| (p.as_str(), s.as_str())).collect();
    let snap = snapshot::Snapshot::from_texts(&texts);
    let policy = config::Policy::load(&snap, &config::Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let a = program::analyze(&snap, &policy).unwrap();
    let reported = diff::full_scan(&a.program, a.findings, &policy);
    let targets = targets::Targets { list: Vec::new(), of: Vec::new(), health: None };
    let cx =
        PlanCx { program: &a.program, policy: &policy, reported: &reported, targets: &targets, budget: crate::plan::Budget::unlimited() };
    let board = Board::new(&a.program);
    let mut cuts = BTreeSet::new();
    for mv in plan::GENERATORS.iter().flat_map(|g| g.on(&board, &cx)).filter(|m| m.kind == MoveKind::BreakCycle) {
        let patch = plan::patch::materialize(&a.program, &mv.edits).unwrap();
        let head = patch.apply(&snap).unwrap();
        let checked = program::analyze(&head, &policy).unwrap();
        assert!(Board::new(&checked.program).components().is_empty(), "{mv:?}");
        cuts.insert(mv.edits);
    }
    assert!(cuts.len() >= 6, "{cuts:?}");
}

#[test]
fn closure_singleton_ranking_matches_search_and_optimizer() {
    let (mut d, mut m) = proposals(3);
    for (i, n) in d.nodes.iter_mut().enumerate() {
        n.conflicts = (0..3).filter(|j| *j != i).collect();
    }
    m[2].payoff.cost.files_edited = 1;
    let rank = |s: &Scored| score(&s.payoff.causes, &Effects::default(), &s.payoff.cost);
    assert_eq!(m.iter().enumerate().max_by_key(|(_, s)| rank(s)).unwrap().0, 1);
    assert_eq!(m.iter().enumerate().min_by(|(_, a), (_, b)| search::compare(&a.payoff, &b.payoff)).unwrap().0, 1);
    assert_eq!(endstate::select(&d, &m), [1]);
    let mut plan = plan::Plan { dag: d, moves: m.clone(), ..Default::default() };
    let output = impact::rank(&plan, &[1, 2, 3]);
    assert_eq!((0..m.len()).max_by_key(|&i| output.score(&plan, i)), Some(1));
    for (i, s) in m.iter().enumerate() {
        assert_eq!(output.score(&plan, i), rank(s));
    }
    plan.dag.record(BTreeMap::from([(2, vec![vec![0]])]));
    let output = impact::rank(&plan, &[1, 2, 3]);
    assert_eq!(output.score(&plan, 0).value, rank(&m[0]).value + 1);
    let lower = CauseSet { value: 10000000, band: 1, ..Default::default() };
    assert!(score(&lower, &Effects::default(), &Cost::default()) < rank(&m[0]));
}

#[test]
fn closure_a_zero_credit_provider_only_appears_with_its_consumer() {
    let (mut d, mut moves) = proposals(3);
    moves[0].clears.clear();
    moves[0].payoff = Default::default();
    d.record(BTreeMap::from([(1, vec![vec![0]])]));
    d.nodes[1].conflicts.push(2);
    d.nodes[2].conflicts.push(1);
    assert_eq!(endstate::select(&d, &moves), [2]);
    moves[1].payoff.causes.value = 7;
    moves[1].payoff.causes.weights.insert(1, 7);
    assert_eq!(endstate::select(&d, &moves), [0, 1]);

    // An expensive provider still belongs in a complete plan when there
    // is no conflict. Stopping at the cheap gain would have a higher ROI.
    d.nodes[1].conflicts.clear();
    d.nodes[2].conflicts.clear();
    d.record(BTreeMap::from([(0, vec![vec![2]])]));
    moves[0].payoff.cost.files_edited = 100;
    assert_eq!(endstate::select(&d, &moves), [0, 1, 2]);
}

#[test]
fn closure_interaction_filter_matches_full_generator_expansion() {
    struct Full;
    impl plan::Generator for Full {
        fn on(&self, board: &Board, cx: &PlanCx) -> Vec<Move> {
            plan::GENERATORS.iter().flat_map(|g| g.on(board, cx)).collect()
        }
        fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
            plan::GENERATORS.iter().flat_map(|g| g.seeds(cx)).collect()
        }
    }
    let snap = snapshot::Snapshot::from_texts(&[
        ("src/a.ts", "import { b } from './b'\nexport const left = 1\nexport function a() { return b() }\n"),
        ("src/b.ts", "import { left } from './a'\nexport function b() { return left }\n"),
        ("src/c.ts", "import { d } from './d'\nexport const right = 2\nexport function c() { return d() }\n"),
        ("src/d.ts", "import { right } from './c'\nexport function d() { return right }\n"),
    ]);
    let policy = config::Policy::load(&snap, &config::Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let a = program::analyze(&snap, &policy).unwrap();
    let reported = diff::full_scan(&a.program, a.findings, &policy);
    let targets = targets::Targets { list: Vec::new(), of: Vec::new(), health: None };
    let cx =
        PlanCx { program: &a.program, policy: &policy, reported: &reported, targets: &targets, budget: crate::plan::Budget::unlimited() };
    let search = |generators: &[&dyn plan::Generator]| {
        let (mut p, start) = search::search(Board::new(&a.program), &cx, generators, vec![], vec![]);
        assert!(p.dag.waves.is_empty() && p.endstate.included.is_empty());
        p.endstate = endstate::compose(&start, &mut p.dag, &p.moves, &cx, &p.links);
        assert!(p.moves.len() >= 2);
        (p.stats.positions, p.moves.into_iter().map(|m| m.mv.edits).collect::<Vec<_>>(), p.endstate.included)
    };
    assert_eq!(search(plan::GENERATORS), search(&[&Full]));
}

use model::RepoPath;
use plan::patch::{FileOp, Patch};
use snapshot::Snapshot;

fn review(s: &Snapshot, dag: &RefactorDag, m: &[Scored], patches: &[Patch]) -> Vec<usize> {
    let policy = config::Policy::load(s, &config::Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let a = program::analyze(s, &policy).unwrap();
    let targets = targets::Targets { list: Vec::new(), of: Vec::new(), health: None };
    let cx = PlanCx { program: &a.program, policy: &policy, reported: &[], targets: &targets, budget: crate::plan::Budget::unlimited() };
    endstate::review::select(dag, m, patches, &cx)
}

fn filler(s: &Snapshot, n: usize) -> Patch {
    let ops = (0..n).map(|i| FileOp::Create(RepoPath::new(format!("fill{i}.test.ts")), "export {}\n".into())).collect();
    Patch::from_ops(s, ops).unwrap()
}

#[test]
fn closure_review_counts_a_shared_writer_once_and_charges_the_required_provider() {
    let s = Snapshot::from_texts(&[("main.ts", "export {}\n"), ("values.ts", "x(1,2)\n")]);
    let change = |at, text: &str| Patch::from_ops(&s, vec![FileOp::Replace(RepoPath::new("values.ts"), at..at + 1, text.into())]).unwrap();
    let create = |path| Patch::from_ops(&s, vec![FileOp::Create(RepoPath::new(path), "export {}\n".into())]).unwrap();
    let patches = [filler(&s, 98), change(2, "3"), create("provider.ts"), change(4, "4"), create("other.ts"), change(4, "5")];
    let (mut d, mut m) = proposals(patches.len());
    d.record(BTreeMap::from([(3, vec![vec![2]])]));
    m[2].clears.clear();
    m[2].payoff = Payoff::default();
    m[0].payoff.causes.band = 1000;
    m[3].payoff.causes.weights.insert(3, 100);
    // Writer 5 overlaps 3. Writer 1 commutes with either. There are only
    // two paths available alongside the 98-path mandatory high-band repair.
    assert_eq!(review(&s, &d, &m, &patches), [0, 1, 2, 3]);
    m[4].payoff.causes.weights.insert(4, 200);
    assert_eq!(review(&s, &d, &m, &patches), [0, 1, 4, 5]);
}

#[test]
fn closure_review_charges_both_rename_paths_and_the_exact_line_multiset() {
    let original = "console.log(1)\n".repeat(1250);
    let order = "a()\nb()\n";
    let s = Snapshot::from_texts(&[("main.ts", "export {}\n"), ("move.ts", &original), ("order.ts", order)]);
    let patch = |op| Patch::from_ops(&s, vec![op]).unwrap();
    let rename = || patch(FileOp::Rename(RepoPath::new("move.ts"), RepoPath::new("moved.ts")));
    let (d, mut m) = proposals(2);
    m[0].payoff.causes.band = 1000;
    assert_eq!(review(&s, &d, &m, &[filler(&s, 98), rename()]), [0, 1]);
    assert_eq!(review(&s, &d, &m, &[filler(&s, 99), rename()]), [0]);
    let (d, mut m) = proposals(4);
    m[0].payoff.causes.band = 1000;
    let patches = [
        rename(),
        patch(FileOp::Replace(RepoPath::new("order.ts"), 0..order.len(), "b()\na()\n".into())),
        patch(FileOp::Create(RepoPath::new("spec.ts"), "test('ok', () => {})\n".into())),
        patch(FileOp::Create(RepoPath::new("one.ts"), "foo()\n".into())),
    ];
    // 1,250 removed plus 1,250 created. Rearrangement and test code add
    // zero production lines, but one more source line breaks the limit.
    assert_eq!(review(&s, &d, &m, &patches), [0, 1, 2]);
    let policy = config::Policy::load(&s, &config::Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let base = program::analyze(&s, &policy).unwrap().program;
    for n in [3, 4] {
        let ops = patches[..n].iter().flat_map(|p| p.ops.clone()).collect();
        let after = Patch::from_ops(&s, ops).unwrap().apply(&s).unwrap();
        let head = program::analyze(&after, &policy).unwrap().program;
        let delta = diff::delta(&head, &base);
        let oversized = delta.iter().find(|f| f.rule.name() == "pr-oversized");
        assert_eq!(oversized.map(|f| f.measure), (n == 4).then_some(2501));
    }
}

#[test]
fn closure_over_a_hundred_real_patches_respects_the_configured_gate() {
    let mut files = vec![("package.json".to_string(), r#"{"private":true,"main":"main.ts"}"#.to_string())];
    let mut root = String::new();
    for i in 0..101 {
        root.push_str(&format!("import {{ read{i} }} from './values{i}'\nconsole.log(read{i}())\n"));
        files.push((format!("values{i}.ts"), format!("export const value{i} = {i}\nexport function read{i}() {{ return value{i} }}\n")));
    }
    files.push(("main.ts".to_string(), root));
    let s = Snapshot::from_texts(&files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect::<Vec<_>>());
    let targets = targets::Targets { list: Vec::new(), of: Vec::new(), health: None };
    for (enabled, expected) in [(true, 100), (false, 101)] {
        let mut only = vec!["unused-export".to_string()];
        if enabled {
            only.push("pr-oversized".to_string());
        }
        let policy = config::Policy::load(&s, &config::Filters { strict: false, only: &only, ignore: &[], allow: None }).unwrap();
        let (base, raw) = program::build(&s, &policy).unwrap();
        let reported = diff::full_scan(&base, gate::gate(&base, raw.clone(), &policy), &policy);
        assert_eq!(reported.len(), 101);
        let plan = plan::run(&base, &policy, &reported, &targets, raw);
        assert_eq!(plan.patches.len(), 101);
        assert_eq!(plan.endstate.included.len(), expected);
        assert_eq!(plan.endstate.patch.files.len(), expected);
        assert!(plan.endstate.verified_zero_regressions);
        let after = plan.endstate.patch.apply(&s).unwrap();
        let head = program::analyze(&after, &policy).unwrap().program;
        assert_eq!(diff::delta(&head, &base).iter().any(|f| f.rule.name() == "pr-oversized"), !enabled);
    }
}

#[test]
fn closure_review_reopens_every_alternative_after_a_whole_revision_failure() {
    let s = Snapshot::from_texts(&[("main.ts", "export {}\n")]);
    let patches = (0..101)
        .map(|i| Patch::from_ops(&s, vec![FileOp::Create(RepoPath::new(format!("part{i}.ts")), "export {}\n".into())]).unwrap())
        .collect::<Vec<_>>();
    let (mut d, m) = proposals(101);
    let best = review(&s, &d, &m, &patches);
    assert_eq!(best, (1..=100).collect::<Vec<_>>());
    d.forbid(&best);
    assert_eq!(review(&s, &d, &m, &patches), (0..=100).filter(|&i| i != 1).collect::<Vec<_>>());
    d.forbidden.push(Conflict { all: vec![0, 3, 5], absent: vec![1] });
    assert_eq!(review(&s, &d, &m, &patches), (0..=100).filter(|&i| i != 2).collect::<Vec<_>>());
}

#[test]
fn closure_forbid_keeps_unrelated_components_separate() {
    let (mut d, mut m) = proposals(120);
    for pair in 0..60 {
        let (a, b) = (2 * pair, 2 * pair + 1);
        d.nodes[a].conflicts.push(b);
        d.nodes[b].conflicts.push(a);
    }
    m[2].payoff.causes.value = 10;
    m[2].payoff.causes.weights.insert(2, 10);
    m[3].payoff.causes.value = 100;
    m[3].payoff.causes.weights.insert(3, 100);
    m[4].payoff.causes.value = 20;
    m[4].payoff.causes.weights.insert(4, 20);
    m[5].payoff.causes.value = 200;
    m[5].payoff.causes.weights.insert(5, 200);

    d.forbid(&[0]);
    d.forbid(&[3, 5]);
    assert!(d.forbidden.iter().all(|f| f.absent.is_empty()), "{:?}", d.forbidden);
    let chosen = endstate::select(&d, &m);
    let mut expected = vec![1, 2, 5];
    expected.extend((3..60).map(|pair| 2 * pair + 1));
    assert_eq!(chosen, expected);

    // Even a clause with a wide `absent` list across unrelated groups stays decoupled:
    // external remedies in unrelated pairs are solved first without collapsing components.
    d.forbidden.pop();
    d.forbidden.push(Conflict { all: vec![3, 5], absent: (10..120).step_by(2).collect() });
    let with_unchosen_remedies = endstate::select(&d, &m);
    assert_eq!(with_unchosen_remedies, expected, "all even remedies are losing alternatives, so [3, 5] stays forbidden");
    d.forbidden.pop();
    d.forbidden.push(Conflict { all: vec![3, 5], absent: vec![11, 21, 31] });
    let with_chosen_remedy = endstate::select(&d, &m);
    let mut expected_repaired = vec![1, 3, 5];
    expected_repaired.extend((3..60).map(|pair| 2 * pair + 1));
    assert_eq!(with_chosen_remedy, expected_repaired);
}

#[test]
fn closure_review_bounds_large_component_and_ignores_generated_headers() {
    let shared: String = (0..25).map(|i| format!("a{i:02}()\n")).collect();
    let s = Snapshot::from_texts(&[("main.ts", "export {}\n"), ("shared.ts", &shared)]);
    let mut patches: Vec<Patch> = (0..25)
        .map(|i| {
            let offset = i * 6;
            Patch::from_ops(&s, vec![FileOp::Replace(RepoPath::new("shared.ts"), offset..offset + 1, "b".into())]).unwrap()
        })
        .collect();
    let generated = format!("// @generated\n{}", "export const x = 1\n".repeat(3000));
    patches.push(Patch::from_ops(&s, vec![FileOp::Create(RepoPath::new("gen.ts"), generated.into())]).unwrap());
    let (d, m) = proposals(patches.len());
    let chosen = review(&s, &d, &m, &patches);
    assert!(chosen.contains(&25), "generated file must not count toward the 2,500-line production limit");
    assert_eq!(chosen.len(), 26, "bounded component search + greedy fallback still selects the full fitting set");
}

#[test]
fn closure_expired_budget_still_verifies_first_batch_and_accounts_for_all_candidates() {
    let mut files = vec![("package.json".to_string(), r#"{"private":true,"main":"main.ts"}"#.to_string())];
    let mut root = String::new();
    for i in 0..20 {
        root.push_str(&format!("import {{ read{i} }} from './values{i}'\nconsole.log(read{i}())\n"));
        files.push((format!("values{i}.ts"), format!("export const value{i} = {i}\nexport function read{i}() {{ return value{i} }}\n")));
    }
    files.push(("main.ts".to_string(), root));
    let s = Snapshot::from_texts(&files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect::<Vec<_>>());
    let policy =
        config::Policy::load(&s, &config::Filters { strict: false, only: &["unused-export".to_string()], ignore: &[], allow: None })
            .unwrap();
    let (base, raw) = program::build(&s, &policy).unwrap();
    let reported = diff::full_scan(&base, gate::gate(&base, raw.clone(), &policy), &policy);
    assert_eq!(reported.len(), 20);
    let targets = targets::Targets { list: Vec::new(), of: Vec::new(), health: None };
    let expired = plan::Budget::of(std::time::Duration::from_millis(1), std::time::Instant::now() - std::time::Duration::from_secs(1));
    assert!(expired.expired());
    let plan = plan::run_with_budget(&base, &policy, &reported, &targets, raw, expired, 123);
    assert_eq!(plan.budget.limit_ms, Some(1));
    assert_eq!(plan.budget.analysis_ms, 123);
    assert_eq!(plan.budget.found, 20);
    assert!(plan.budget.judge_runs >= 1);
    assert!(plan.budget.checked >= 1, "must verify at least the first batch even when already expired: {:?}", plan.budget);
    assert!(plan.budget.not_reached > 0, "remaining candidates after the first batch must be marked not_reached: {:?}", plan.budget);
    assert!(!plan.budget.complete);
    assert_eq!(plan.budget.found, plan.budget.checked + plan.budget.rejected + plan.budget.not_reached);
    assert_eq!(plan.patches.len(), plan.budget.checked as usize);
    assert!(plan.patches.iter().all(|p| !p.files.is_empty() && p.files.iter().all(|f| !f.unified.is_empty())));
    assert!(plan.endstate.verified_zero_regressions);
    assert!(!plan.endstate.included.is_empty());
    assert!(plan.endstate.patch.files.iter().all(|f| !f.unified.is_empty()));
    assert!(plan.endstate.patch.apply(&s).is_ok());
    let not_reached_advice = plan.advice.iter().filter(|a| a.classification == "not_reached").count();
    assert_eq!(not_reached_advice, plan.budget.not_reached as usize);
}
