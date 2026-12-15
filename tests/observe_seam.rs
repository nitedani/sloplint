use slopzero::config::{Filters, Policy};
use slopzero::flow::interp::{self, Cx, Target};
use slopzero::flow::observe::{self, Certainty, Cut, ResolvedTarget, ThrowMode};
use slopzero::flow::query::{self, Def};
use slopzero::flow::{protocol, taint};
use slopzero::model::{FlowKind, Op, Program, Resolution, Test, Throws};
use slopzero::program::places::{Body, Edge, Site};
use slopzero::program::semantics::Observation;
use slopzero::snapshot::Snapshot;

fn build(files: &[(&str, &str)]) -> Program {
    let snapshot = Snapshot::from_texts(files);
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    slopzero::program::build(&snapshot, &policy).unwrap().0
}

fn function<'p>(program: &'p Program, name: &str) -> Cx<'p> {
    let id = (0..program.calls.functions.len()).find(|&id| program.function(id).name.as_deref() == Some(name)).unwrap();
    Cx::new(program, &program.summaries, id).unwrap()
}

fn calls(cx: &Cx) -> Vec<u32> {
    (0..cx.body.ops.len() as u32).filter(|&i| matches!(cx.body.ops[i as usize], Op::Call { .. })).collect()
}

#[test]
fn the_join_keeps_both_writes_and_each_arm_keeps_its_guard() {
    let program = build(&[(
        "a.ts",
        "export function f(flag: boolean) {
        let n = 0
        if (flag) n = 1
        else n = 2
        return String(n)
    }",
    )]);
    let cx = function(&program, "f");
    let at = calls(&cx)[0];
    let Op::Call { args, .. } = &cx.body.ops[at as usize] else { unreachable!() };
    let local = args[0].value;
    let writes = observe::reaching(&cx, local, at);
    assert_eq!(writes, query::reaching_writes(cx.body, local, cx.body.spans[at as usize]));
    assert_eq!(writes.len(), 2);
    assert!(observe::guards(&cx, at).is_empty());
    assert_eq!(cx.definition(local, at), None);
    for write in writes {
        let Def::Op(i) = write else { panic!("entry value survived the assignment") };
        let guards = observe::guards(&cx, i);
        let [guard] = guards.as_slice() else { panic!("{guards:?}") };
        assert_eq!((guard.on, guard.test, &guard.versions[..]), (0, &Test::Truthy, &[Def::Entry][..]));
        assert_eq!(guard.holds, cx.body.spans[i as usize].line == 3);
    }
}

#[test]
fn a_deferred_callback_and_a_rejection_cross_the_handler() {
    let program = build(&[(
        "a.ts",
        "export async function f(work: Promise<void>) {
        const cb = () => console.log('later')
        queueMicrotask(cb)
        try { await work } catch { return String('caught') }
    }",
    )]);
    let cx = function(&program, "f");
    let body = Body::Function(cx.id);
    let context = program.calls.semantics.cases.keys().find(|c| c.body == body).unwrap();
    let [schedule, handler] = calls(&cx)[..] else { panic!() };
    let start = cx.body.ops.iter().position(|op| matches!(op, Op::Closure { .. })).unwrap() as u32;
    let wait = cx.body.ops.iter().position(|op| matches!(op, Op::Await { .. })).unwrap() as u32;
    let events = observe::events(&program, context).unwrap();
    for (op, continuation) in [(schedule, Edge::Suspend), (wait, Edge::Suspend), (wait, Edge::Throw)] {
        assert!(events.contains(&Site { body, op, continuation }), "{events:?}");
    }
    assert_eq!(observe::cuts(&cx, context, start, handler).unwrap(), [Cut::Suspend(schedule), Cut::Suspend(wait), Cut::Op(wait)]);
    assert!(observe::cuts(&cx, context, handler, start).unwrap().is_empty());
}

#[test]
fn barrel_aliases_reach_the_implementation_and_only_the_global_constructs_a_platform_decoder() {
    let program = build(&[
        ("helper.ts", "export function piece(s: string) { return s.trim() }"),
        ("barrel.ts", "export {piece as part} from './helper'"),
        (
            "a.ts",
            "import {part as read} from './barrel'
            import {readFileSync as load} from 'node:fs'
            export function demo() { read('text'); load('input'); return new TextDecoder() }",
        ),
        (
            "b.ts",
            "class TextDecoder { decode() { return 'mine' } }
            export function shadow() { return new TextDecoder().decode() }
            function one(x: string) { return 1 }
            function two(y: string) { return 2 }
            export function choose(f: typeof one | typeof two) { return f('a') }",
        ),
    ]);
    let cx = function(&program, "demo");
    let [helper, fs, decoder] = calls(&cx)[..] else { panic!() };
    let piece = function(&program, "piece").id;
    assert_eq!(observe::target(&cx, helper), ResolvedTarget::Function(piece));
    assert!(matches!(interp::resolve(&cx, helper), Target::Function { id, .. } if id == piece));
    assert!(matches!(
        observe::target(&cx, fs),
        ResolvedTarget::Imported { module: "node:fs", name: "readFileSync", resolution: Resolution::Builtin }
    ));
    assert_eq!(observe::target(&cx, decoder), ResolvedTarget::Global { name: "TextDecoder", constructor: true });
    assert!(matches!(interp::resolve(&cx, decoder), Target::Platform(_)));
    let shadow = function(&program, "shadow");
    let [ctor, decode] = calls(&shadow)[..] else { panic!() };
    assert!(matches!(observe::target(&shadow, ctor), ResolvedTarget::Unknown(_)));
    assert!(matches!(interp::resolve(&shadow, ctor), Target::Unknown));
    assert_eq!(observe::target(&shadow, decode), ResolvedTarget::Function(function(&program, "decode").id));
    let choice = function(&program, "choose");
    let at = calls(&choice)[0];
    assert!(matches!(observe::target(&choice, at), ResolvedTarget::Ambiguous([_, _])));
    assert!(matches!(interp::resolve(&choice, at), Target::Unknown));
}

#[test]
fn throw_evidence_separates_possible_handler_paths_from_proven_failures() {
    let program = build(&[(
        "a.ts",
        "export async function f(run: () => void, work: Promise<string>) {
        run()
        JSON.parse('text')
        await work
        return String(1)
    }",
    )]);
    let cx = function(&program, "f");
    let [unknown, parse, string] = calls(&cx)[..] else { panic!() };
    let wait = cx.body.ops.iter().position(|op| matches!(op, Op::Await { .. })).unwrap() as u32;
    for (at, interpreted, proven) in [(parse, true, true), (wait, true, true), (unknown, true, false), (string, false, false)] {
        let op = &cx.body.ops[at as usize];
        assert!(query::implicit_throw(op));
        assert!(observe::may_throw(op, ThrowMode::Handler));
        assert_eq!(observe::may_throw(op, ThrowMode::Interpreted(&cx, at, &|_| false)), interpreted, "{op:?}");
        assert_eq!(observe::may_throw(op, ThrowMode::Proven(&cx, at)), proven, "{op:?}");
    }
}

#[test]
fn missing_receiver_evidence_stays_open() {
    let program = build(&[(
        "a.ts",
        "export function read(x: any) { return x.value }
        read({value: 1})
        read(null)",
    )]);
    let cx = function(&program, "read");
    let body = Body::Function(cx.id);
    let op = cx.body.ops.iter().position(|op| matches!(op, Op::Load { .. })).unwrap() as u32;
    let at = Site::new(body, op);
    let answers: Vec<_> = program
        .calls
        .semantics
        .cases
        .keys()
        .filter(|c| c.body == body)
        .map(|context| observe::readable(&program, Observation { at, context }))
        .collect();
    assert!(answers.contains(&Certainty::Established), "{answers:?}");
    assert!(answers.contains(&Certainty::Violated(at)), "{answers:?}");
    assert!(answers.iter().any(|a| matches!(a, Certainty::Open(_))), "{answers:?}");
}

#[test]
fn the_same_failure_reaches_a_summary_a_skipped_release_and_a_tainted_handler() {
    let program = build(&[(
        "a.ts",
        "function parse(input: string) {
            const timer = setTimeout(() => {}, 10)
            JSON.parse(input)
            clearTimeout(timer)
        }
        export function run(input: string) {
            try { parse(input) } catch { return decodeURIComponent(location.hash) }
        }",
    )]);
    let parse = function(&program, "parse").id;
    let run = function(&program, "run").id;
    assert!(matches!(program.summaries[parse].throws, Throws::May { sync: true, .. }));
    assert!(protocol::resource_leaks(&program).iter().any(|f| f.function == parse));
    assert!(taint::analyze(&program).iter().any(|f| f.function == run && f.kind == FlowKind::PartialFunctionOnExternalText));
}
