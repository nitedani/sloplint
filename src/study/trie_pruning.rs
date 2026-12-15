//! Check a recovered pruning predicate against single-key deletion on every reachable tree in scope.

use super::heap_flow::{self, Kind, Origin, Trace, Value};
use super::{StudyCase, StudySite, StudyStatus};
use crate::model::{AllocKind, BinOp, CalleeRef, Const, FileId, FunctionId, Key, Op, Program, Slot, UnOp};
use serde::Serialize;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

struct Pruning {
    name: String,
    digests: Vec<(String, String)>,
    sites: Vec<StudySite>,
    mask: Option<u8>,
}

#[derive(PartialEq, Eq)]
struct Shape<'p> {
    root: &'p str,
    letter: &'p str,
    edges: [&'p str; 3],
    value: &'p str,
}

struct Walk<'p> {
    shape: Shape<'p>,
    node: Value,
    directions: [Value; 2],
    terminal: Value,
}

fn absent(tr: &Trace, v: Value) -> Option<Value> {
    let Kind::Binary(BinOp::StrictEq, x, y) = tr.values[v] else { return None };
    if matches!(tr.values[x], Kind::Undefined) {
        Some(y)
    } else if matches!(tr.values[y], Kind::Undefined) {
        Some(x)
    } else {
        None
    }
}

fn movement(tr: &Trace, guard: Value, [left, right]: [Value; 2]) -> Option<i32> {
    let terms = tr.terms(guard);
    if terms.contains(&left) {
        return Some(-1);
    }
    if terms.contains(&right) {
        return Some(1);
    }
    [left, right].iter().all(|&g| terms.iter().any(|&v| matches!(tr.values[v], Kind::Unary(UnOp::Not, x) if x == g))).then_some(0)
}

fn walk<'p>(tr: &Trace<'p>) -> Option<Walk<'p>> {
    let (cursor, length, key) = tr.loops.iter().find_map(|&g| {
        let (i, len) = tr.ascending(g)?;
        let Kind::Field(key, "length") = tr.values[len] else { return None };
        (matches!(tr.values[key], Kind::Input(1)) && tr.integer(i) == Some(0)).then_some((i, len, key))
    })?;
    let (less, ch, field) = tr.branches.iter().find_map(|&(g, _)| {
        let (ch, field) = tr.ascending(g)?;
        matches!(tr.values[ch], Kind::Index(k, i) if k == key && i == cursor).then_some((g, ch, field))
    })?;
    let greater = tr.branches.iter().find(|&&(g, _)| tr.ascending(g) == Some((field, ch)))?.0;
    let directions = [less, greater];
    let Kind::Field(node, letter) = tr.values[field] else { return None };
    let root = tr.alternatives(node).into_iter().find_map(|v| {
        let Kind::Field(base, key) = tr.values[v] else { return None };
        matches!(tr.values[base], Kind::Input(0)).then_some(key)
    })?;
    let mut edges = [None; 3];
    let mut advances = 0;
    for u in &tr.updates {
        if u.cell == node {
            let edge = tr.alternatives(u.value).into_iter().find_map(|v| tr.field(v, node));
            if let Some(edge) = edge {
                let idx = (movement(tr, u.guard, directions)? + 1) as usize;
                if edges[idx].replace(edge).is_some() {
                    return None;
                }
            } else if !matches!(tr.values[u.value], Kind::Object(AllocKind::Object)) {
                return None;
            }
        } else if u.cell == cursor {
            if !matches!(tr.values[u.value], Kind::Binary(BinOp::Add, a, b) if a == cursor && tr.integer(b) == Some(1))
                || movement(tr, u.guard, directions) != Some(0)
            {
                return None;
            }
            advances += 1;
        }
    }
    let edges = [edges[0]?, edges[1]?, edges[2]?];
    let terminal = tr
        .branches
        .iter()
        .find(|&&(g, _)| {
            matches!(tr.values[g], Kind::Binary(BinOp::StrictEq, x, y)
        if x == cursor && matches!(tr.values[y], Kind::Binary(BinOp::Sub, len, one) if len == length && tr.integer(one) == Some(1)))
        })?
        .0;
    let value = tr.branches.iter().find_map(|&(g, _)| {
        let key = tr.field(absent(tr, g)?, node)?;
        (g > terminal && key != letter && !edges.contains(&key)).then_some(key)
    })?;
    if advances == 0 || edges.into_iter().collect::<BTreeSet<_>>().len() != 3 {
        return None;
    }
    Some(Walk { shape: Shape { root, letter, edges, value }, node, directions, terminal })
}

fn path_index(tr: &Trace, v: Value, path: Value, delta: i32) -> bool {
    matches!(tr.values[v], Kind::Binary(BinOp::Sub, len, n) if tr.field(len, path) == Some("length") && tr.integer(n) == Some(delta))
}

fn next_child(tr: &Trace, v: Value, path: Value, index: Value) -> bool {
    matches!(tr.values[v], Kind::Index(base, j) if base == path &&
        matches!(tr.values[j], Kind::Binary(BinOp::Add, i, one) if i == index && tr.integer(one) == Some(1)))
}

fn mask(tr: &Trace, shape: &Shape, chosen: Value, child: Value, header: Value) -> Option<u8> {
    let guard = *tr.first_guards.get(&chosen)?;
    let fields = [shape.value, shape.edges[0], shape.edges[1], shape.edges[2]];
    let mut bits = 0;
    let mut pending = tr.terms(guard);
    while let Some(test) = pending.pop() {
        if test <= header || matches!(tr.values[test], Kind::Unary(UnOp::Not, x) if x < header) {
            continue;
        }
        if let Kind::Choice(g, a, b) = tr.values[test]
            && tr.terms(g).contains(&a)
        {
            pending.extend([a, b]);
            continue;
        }
        let key = tr.field(absent(tr, test)?, child)?;
        bits |= 8 >> fields.iter().position(|&k| k == key)?;
    }
    (bits != 0).then_some(bits)
}

struct Rebuild<'p> {
    count: &'p str,
    payload: Option<&'p str>,
    mask: Option<u8>,
    at: Origin,
}

fn rebuild<'p>(tr: &Trace<'p>, walk: &Walk<'p>, deleting: bool) -> Option<Rebuild<'p>> {
    let shape = &walk.shape;
    let (header, index, path) = tr.loops.iter().find_map(|&g| {
        let Kind::Binary(BinOp::Ge, j, zero) = tr.values[g] else { return None };
        let Kind::Binary(BinOp::Sub, len, _) = tr.values[j] else { return None };
        let Kind::Field(path, "length") = tr.values[len] else { return None };
        (tr.integer(zero) == Some(0) && path_index(tr, j, path, 2)).then_some((g, j, path))
    })?;
    if !tr.updates.iter().any(|u| {
        u.cell == index && matches!(tr.values[u.value], Kind::Binary(BinOp::Sub, j, one) if j == index && tr.integer(one) == Some(1))
    }) {
        return None;
    }
    let (size, count) = tr.values.iter().enumerate().find_map(|(v, k)| {
        let Kind::Binary(op, x, one) = *k else { return None };
        (op == if deleting { BinOp::Sub } else { BinOp::Add } && tr.integer(one) == Some(1)).then_some((v, tr.field(x, walk.node)?))
    })?;
    let is_root = |v: Value| matches!(tr.values[v], Kind::Index(p, i) if p == path && tr.integer(i) == Some(0));
    if !tr.writes.iter().any(|w| matches!(tr.values[w.cell], Kind::Field(base, key) if key == count && is_root(base) && w.value == size))
        || !tr.returns.iter().flat_map(|&(v, _)| tr.alternatives(v)).any(|v| tr.properties(v).get(shape.root).is_some_and(|&x| is_root(x)))
    {
        return None;
    }
    let terminal = tr.writes.iter().find(|w| matches!(tr.values[w.cell], Kind::Index(p, i) if p == path && path_index(tr, i, path, 1)))?;
    let leaf = tr.properties(terminal.value);
    let Kind::Field(original, letter) = tr.values[*leaf.get(shape.letter)?] else { return None };
    if letter != shape.letter || shape.edges.iter().any(|&edge| leaf.get(edge).is_none_or(|&v| tr.field(v, original) != Some(edge))) {
        return None;
    }
    let payload = if deleting {
        if !matches!(tr.values[original], Kind::Index(p, i) if p == path && path_index(tr, i, path, 1))
            || leaf.contains_key(shape.value)
            || leaf.get(count) != Some(&size)
        {
            return None;
        }
        None
    } else {
        if original != walk.node || !tr.terms(terminal.guard).contains(&walk.terminal) {
            return None;
        }
        Some(
            tr.properties(*leaf.get(shape.value)?)
                .into_iter()
                .find_map(|(field, v)| matches!(tr.values[v], Kind::Input(2)).then_some(field))?,
        )
    };
    let (direction, dirs) = tr.values.iter().enumerate().find_map(|(v, k)| match *k {
        Kind::Index(base, i) if i == index && base != path && matches!(tr.values[base], Kind::Object(AllocKind::Array)) => Some((v, base)),
        _ => None,
    })?;
    let mut turns = BTreeSet::new();
    for c in tr.calls.iter().filter(|c| c.name == "push" && c.receiver == dirs) {
        let dir = movement(tr, c.guard, walk.directions)?;
        if tr.integer(*c.args.first()?) != Some(dir) {
            return None;
        }
        if deleting
            && !tr
                .calls
                .iter()
                .any(|push| push.name == "push" && push.receiver == path && push.args == [walk.node] && push.guard == c.guard)
        {
            return None;
        }
        turns.insert(dir);
    }
    if turns.len() != 3 || !tr.calls.iter().any(|c| c.name == "push" && c.receiver == path && c.args == [walk.node]) {
        return None;
    }
    let tag = |d| {
        tr.branches.iter().find_map(|&(g, _)| {
            matches!(tr.values[g], Kind::Binary(BinOp::StrictEq, x, y) if x == direction && tr.integer(y) == Some(d)).then_some(g)
        })
    };
    let tests = [tag(-1)?, tag(1)?];
    let mut seen = BTreeSet::new();
    let mut selected = None;
    for w in tr.writes.iter().filter(|w| matches!(tr.values[w.cell], Kind::Index(p, j) if p == path && j == index)) {
        let dir = movement(tr, w.guard, tests)?;
        let changed = shape.edges[(dir + 1) as usize];
        let fields = tr.properties(w.value);
        if !seen.insert(dir) || fields.len() != 6 || fields.get(count) != Some(&size) {
            return None;
        }
        for key in [shape.letter, shape.value].into_iter().chain(shape.edges).filter(|&k| k != changed) {
            let Kind::Field(parent, source) = tr.values[*fields.get(key)?] else { return None };
            if source != key || !matches!(tr.values[parent], Kind::Index(p, j) if p == path && j == index) {
                return None;
            }
        }
        let link = *fields.get(changed)?;
        if deleting {
            if *selected.get_or_insert(link) != link {
                return None;
            }
        } else if !next_child(tr, link, path, index) {
            return None;
        }
    }
    if seen.len() != 3 {
        return None;
    }
    if let Some(chosen) = selected {
        let Kind::Choice(_, gone, child) = tr.values[chosen] else { return None };
        if !matches!(tr.values[gone], Kind::Undefined) || !next_child(tr, child, path, index) {
            return None;
        }
        return Some(Rebuild { count, payload, mask: Some(mask(tr, shape, chosen, child, header)?), at: tr.origins[chosen] });
    }
    Some(Rebuild { count, payload, mask: None, at: terminal.at })
}

fn lookup(tr: &Trace, walk: &Walk, payload: &str) -> bool {
    tr.returns.iter().any(|&(v, g)| {
        tr.terms(g).contains(&walk.terminal)
            && tr.dependencies(v).into_iter().any(
                |x| matches!(tr.values[x], Kind::Field(parent, k) if k == payload && tr.field(parent, walk.node) == Some(walk.shape.value)),
            )
    })
}

// A module can export the operation itself or an imported arity adapter applied to its closure.
fn exports(p: &Program, file: FileId) -> BTreeMap<FunctionId, Option<Slot>> {
    let facts = &p.files[file];
    let mut ops = BTreeMap::new();
    for id in p.functions_of(file) {
        if !p.function(id).exported_as.is_empty() {
            ops.insert(id, None);
        }
    }
    let Some(b) = facts.initializer.as_ref() else { return ops };
    let def = |l| b.ops.iter().find(|op| op.defines() == Some(l));
    for op in &b.ops {
        let Op::StoreOuter { slot: Slot::Module(binding), from } = op else { continue };
        if !b.export_bindings.values().any(|a| a == binding) {
            continue;
        }
        let Some(Op::Call { callee: CalleeRef::Value(f), args, .. }) = def(*from) else { continue };
        let [arity, closure] = args.as_slice() else { continue };
        let Some(Op::Closure { function, .. }) = def(closure.value) else { continue };
        let Some(Op::LoadOuter { slot: slot @ Slot::Import { .. }, .. }) = def(*f) else { continue };
        let id = p.functions_of(file).start + function;
        if matches!(def(arity.value), Some(Op::Const { value: Const::Number(n), .. }) if *n == p.function(id).params.len() as f64) {
            ops.insert(id, Some(slot.clone()));
        }
    }
    ops
}

fn pruning_site(tr: &Trace) -> Option<Origin> {
    tr.writes.iter().find_map(|w| {
        if !matches!(tr.values[w.cell], Kind::Field(_, _)) {
            return None;
        }
        let Kind::Choice(_, gone, child) = tr.values[w.value] else { return None };
        (matches!(tr.values[gone], Kind::Undefined) && matches!(tr.values[child], Kind::Index(..))).then_some(tr.origins[w.value])
    })
}

fn extract_program(p: &Program) -> Vec<Pruning> {
    let mut result = vec![];
    let files: BTreeSet<_> = heap_flow::functions(p)
        .filter_map(|(id, b)| {
            (b.order.iter().filter(|(_, head)| *head).count() >= 2
                && b.ops.iter().any(|op| matches!(op, Op::Store { key: Key::Dynamic(_), .. })))
            .then_some(p.calls.functions[id].0)
        })
        .collect();
    for file in files {
        let ops = exports(p, file);
        let traces: Vec<_> = ops
            .keys()
            .copied()
            .filter(|&id| matches!(p.function(id).params.len(), 2 | 3) && !p.function(id).is_async && !p.function(id).is_generator)
            .map(|id| Trace::new(p, id))
            .collect();
        for tr in &traces {
            if tr.incomplete || p.function(tr.root).params.len() != 2 {
                continue;
            }
            let Some(site) = pruning_site(tr) else { continue };
            let mut sites = vec![site.site(p, "Pruning the reconstructed child")];
            let checked = || {
                let delete = walk(tr)?;
                let removal = rebuild(tr, &delete, true)?;
                let peers = || traces.iter().filter(|peer| !peer.incomplete && ops[&peer.root] == ops[&tr.root] && peer.root != tr.root);
                let inserted = peers().find_map(|peer| {
                    let other = walk(peer)?;
                    if other.shape != delete.shape {
                        return None;
                    }
                    let insert = rebuild(peer, &other, false)?;
                    (insert.count == removal.count).then_some(insert)
                })?;
                let read = peers().find(|peer| {
                    walk(peer).is_some_and(|w| w.shape == delete.shape && inserted.payload.is_some_and(|k| lookup(peer, &w, k)))
                })?;
                Some((removal.mask?, inserted.at, Origin::function(p, read.root)))
            };
            let mask = checked().map(|(bits, insert, read)| {
                sites.push(insert.site(p, "Insertion stores the terminal value"));
                sites.push(read.site(p, "Lookup reads the same terminal value"));
                bits
            });
            result.push(Pruning { name: heap_flow::name(p, tr.root).to_string(), digests: heap_flow::digests(p, &sites), sites, mask });
        }
    }
    result
}

const WORDS: [&str; 14] = ["a", "b", "aa", "ab", "ba", "bb", "aaa", "aab", "aba", "abb", "baa", "bab", "bba", "bbb"];

#[derive(Clone)]
struct Node {
    letter: u8,
    value: Option<usize>,
    children: [Option<Box<Node>>; 3],
}

impl Node {
    fn new(letter: u8) -> Self {
        Self { letter, value: None, children: Default::default() }
    }

    fn step<'a>(&self, key: &'a [u8]) -> Option<(usize, &'a [u8])> {
        match key[0].cmp(&self.letter) {
            Ordering::Less => Some((0, key)),
            Ordering::Equal if key.len() == 1 => None,
            Ordering::Equal => Some((1, &key[1..])),
            Ordering::Greater => Some((2, key)),
        }
    }

    fn insert(&mut self, key: &[u8], value: usize) {
        if let Some((edge, rest)) = self.step(key) {
            self.children[edge].get_or_insert_with(|| Box::new(Self::new(rest[0]))).insert(rest, value);
        } else {
            self.value = Some(value);
        }
    }

    fn lookup(&self, key: &[u8]) -> Option<usize> {
        match self.step(key) {
            None => self.value,
            Some((edge, rest)) => self.children[edge].as_ref()?.lookup(rest),
        }
    }

    fn occupancy(&self) -> u8 {
        self.children.iter().fold(u8::from(self.value.is_some()), |bits, child| (bits << 1) | u8::from(child.is_some()))
    }

    fn remove(&mut self, key: &[u8], mask: u8) -> bool {
        let Some((edge, rest)) = self.step(key) else {
            return self.value.take().is_some();
        };
        let Some(child) = &mut self.children[edge] else { return false };
        if !child.remove(rest, mask) {
            return false;
        }
        // Only a parent prunes the rebuilt child. The root always survives.
        if child.occupancy() & mask == 0 {
            self.children[edge] = None;
        }
        true
    }
}

#[derive(Serialize)]
struct Witness {
    inserts: Vec<&'static str>,
    remove: &'static str,
    lost: &'static str,
    expected: usize,
}

impl Witness {
    fn rank(&self) -> (usize, usize, &[&str], &str) {
        (self.inserts.len(), self.inserts.iter().map(|k| k.len()).sum::<usize>() + self.remove.len(), &self.inserts, self.remove)
    }
}

#[derive(Default, Serialize)]
struct Proof {
    mask: u8,
    total_cases: usize,
    failures: usize,
    // Bucket zero counts absent targets, buckets 1..=3 count present targets by insertion count.
    cases_by_insertions: [usize; 4],
    failures_by_insertions: [usize; 4],
    witness: Option<Witness>,
}

impl Proof {
    fn enumerate(&mut self, keys: &mut Vec<&'static str>) {
        if !keys.is_empty() {
            self.check_tree(keys);
        }
        if keys.len() < 3 {
            for word in WORDS {
                if !keys.contains(&word) {
                    keys.push(word);
                    self.enumerate(keys);
                    keys.pop();
                }
            }
        }
    }

    fn check_tree(&mut self, keys: &[&'static str]) {
        let mut tree = Node::new(keys[0].as_bytes()[0]);
        let mut map = BTreeMap::new();
        for (i, &key) in keys.iter().enumerate() {
            tree.insert(key.as_bytes(), i);
            map.insert(key, i);
        }
        for (&key, &value) in &map {
            assert_eq!(tree.lookup(key.as_bytes()), Some(value));
        }
        for remove in WORDS {
            let mut actual = tree.clone();
            let mut expected = map.clone();
            let present = expected.remove(remove).is_some();
            assert_eq!(actual.remove(remove.as_bytes(), self.mask), present);
            let bucket = if present { keys.len() } else { 0 };
            self.total_cases += 1;
            self.cases_by_insertions[bucket] += 1;

            let mut loss = None;
            for key in WORDS {
                let found = actual.lookup(key.as_bytes());
                let wanted = expected.get(key).copied();
                if found != wanted {
                    assert!(found.is_none());
                    loss.get_or_insert((key, wanted.unwrap()));
                }
            }
            if let Some((lost, value)) = loss {
                self.failures += 1;
                self.failures_by_insertions[bucket] += 1;
                let witness = Witness { inserts: keys.to_vec(), remove, lost, expected: value };
                if self.witness.as_ref().is_none_or(|old| witness.rank() < old.rank()) {
                    self.witness = Some(witness);
                }
            }
        }
    }
}

// The four slot checks fully determine the model, including across diff and fix-planning passes.
fn proof_for(mask: u8) -> &'static Proof {
    static PROOFS: [std::sync::OnceLock<Proof>; 16] = [const { std::sync::OnceLock::new() }; 16];
    PROOFS[usize::from(mask)].get_or_init(|| {
        let mut proof = Proof { mask, ..Proof::default() };
        proof.enumerate(&mut vec![]);
        proof
    })
}

fn study(pruning: Pruning, base: Option<u8>) -> StudyCase {
    let path = &pruning.sites[0].path;
    let mut case = StudyCase {
        study: "trie-pruning".into(),
        id: format!("trie-pruning:{path}:{}", pruning.name),
        title: "Ternary search tree deletion".into(),
        headline: String::new(),
        status: StudyStatus::Unknown,
        scope: "One to three distinct binary words of length 1–3, in every order, then one deletion and all 14 lookups".into(),
        assumptions: vec![
            "The exported operations use ordinary arrays and single-key map semantics.".into(),
            "Imported adapters preserve the supplied operation and distinguish present from absent results.".into(),
        ],
        source_digests: pruning.digests,
        sites: pruning.sites,
        summary_metrics: vec![],
        input: String::new(),
        observations: vec![],
        alternatives: vec![],
        interactive: None,
        coverage: String::new(),
        unknown_reason: None,
    };
    let Some(mask) = pruning.mask else {
        case.unknown_reason = Some("Could not verify a shared insertion, lookup and single-key deletion with a pure pruning test.".into());
        return case;
    };
    let proof = proof_for(mask);
    let mut data = serde_json::json!(proof);
    if let Some(previous) = base {
        data["diff_contrast"] = serde_json::json!({"base_failures": proof_for(previous).failures, "head_failures": proof.failures});
    }
    case.interactive = Some(data);
    case.coverage = format!("{} / {} deletions lose another key", proof.failures, proof.total_cases);
    case.headline = format!("Ternary search tree pruning: {}", case.coverage);
    case.summary_metrics = vec![("Checked slots (value, left, middle, right)".into(), format!("{mask:04b}"))];
    case.status = StudyStatus::ExhaustiveWithinScope;
    if let Some(w) = &proof.witness {
        case.status = StudyStatus::Witness;
        let entries = w.inserts.iter().enumerate().map(|(i, k)| format!("{k} -> {i}")).collect::<Vec<_>>().join(", ");
        case.input = format!("insert {entries}; remove {}", w.remove);
        case.observations.push(format!("lookup({:?}) returns None, expected Some({})", w.lost, w.expected));
        case.observations.push(format!("Checked slots (value, left, middle, right): {mask:04b}"));
    }
    case
}

pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head = extract_program(program);
    let mut base = BTreeMap::new();
    if let Some(before) = before {
        for p in extract_program(before) {
            base.insert((p.sites[0].path.clone(), p.name), p.mask);
        }
    }
    head.into_iter()
        .map(|p| {
            let previous = base.get(&(p.sites[0].path.clone(), p.name.clone())).copied().flatten();
            study(p, previous)
        })
        .collect()
}
