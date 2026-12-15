//! Check a recovered pruning predicate against single-key deletion on every reachable tree in scope.

use super::{StudyCase, StudyStatus};
use crate::front::study_trie_pruning::{self, Pruning};
use crate::model::Program;
use serde::Serialize;
use std::cmp::Ordering;
use std::collections::BTreeMap;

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

fn study(pruning: Pruning, proofs: &BTreeMap<u8, Proof>, base: Option<u8>) -> StudyCase {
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
        source_digests: vec![(path.clone(), pruning.digest)],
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
    let proof = &proofs[&mask];
    let mut data = serde_json::json!(proof);
    if let Some(previous) = base {
        data["diff_contrast"] = serde_json::json!({"base_failures": proofs[&previous].failures, "head_failures": proof.failures});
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
    let head = study_trie_pruning::extract_program(program);
    let mut base = BTreeMap::new();
    if let Some(before) = before {
        for p in study_trie_pruning::extract_program(before) {
            base.insert((p.sites[0].path.clone(), p.name), p.mask);
        }
    }
    let mut proofs = BTreeMap::new();
    head.into_iter()
        .map(|p| {
            let previous = base.get(&(p.sites[0].path.clone(), p.name.clone())).copied().flatten();
            for mask in [p.mask, previous].into_iter().flatten() {
                proofs.entry(mask).or_insert_with(|| {
                    let mut proof = Proof { mask, ..Proof::default() };
                    proof.enumerate(&mut vec![]);
                    proof
                });
            }
            study(p, &proofs, previous)
        })
        .collect()
}
