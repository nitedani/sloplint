//! Compare the cached starts after a splice with the ends of separators in the edited document.

use super::{StudyCase, StudySite, StudyStatus, word_flow};
use crate::model::Program;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Invalidation {
    None,
    LeftOrRightJoin,
    LeftAndRightJoin,
    LeftOnly,
    RightOnly,
}

impl Invalidation {
    pub(super) fn rebuilds(self, left: bool, right: bool) -> bool {
        match self {
            Self::None => false,
            Self::LeftOrRightJoin => left || right,
            Self::LeftAndRightJoin => left && right,
            Self::LeftOnly => left,
            Self::RightOnly => right,
        }
    }
}

pub(crate) struct Document {
    pub id: String,
    pub source_digests: Vec<(String, String)>,
    pub sites: Vec<StudySite>,
    pub policy: Result<Invalidation, &'static str>,
}

fn words(len: usize) -> impl Iterator<Item = String> {
    (0..3_usize.pow(len as u32)).map(move |mut n| {
        let mut word = vec!['x'; len];
        for ch in word.iter_mut().rev() {
            *ch = ['\n', '\r', 'x'][n % 3];
            n /= 3;
        }
        word.into_iter().collect()
    })
}

fn inside_pair(text: &str, at: usize) -> bool {
    text[..at].ends_with('\r') && text[at..].starts_with('\n')
}

fn scan(text: &str) -> Vec<usize> {
    let mut starts = vec![0];
    let mut i = 0;
    while i < text.len() {
        let ch = text.as_bytes()[i];
        i += 1;
        if ch == b'\r' && text.as_bytes().get(i) == Some(&b'\n') {
            i += 1;
        }
        if matches!(ch, b'\r' | b'\n') {
            starts.push(i);
        }
    }
    starts
}

fn splice(old: &[usize], i: usize, j: usize, insert: &str) -> Vec<usize> {
    let mut starts = old.to_vec();
    let first = starts.partition_point(|&x| x <= i);
    let end = starts.partition_point(|&x| x <= j);
    let added = scan(insert);
    starts.splice(first..end, added[1..].iter().map(|x| x + i));
    for x in &mut starts[first + added.len() - 1..] {
        *x = *x + insert.len() - (j - i);
    }
    starts
}

// Independent oracle: each separator ends at LF or at a CR with no following LF.
fn expected(text: &str) -> Vec<usize> {
    let bytes = text.as_bytes();
    std::iter::once(0)
        .chain((1..=bytes.len()).filter(|&i| bytes[i - 1] == b'\n' || bytes[i - 1] == b'\r' && bytes.get(i) != Some(&b'\n')))
        .collect()
}

const GROUPS: [&str; 5] = ["Left only", "Right only", "Both ends", "Deletion", "Neither"];

#[derive(Default)]
struct Count {
    failures: usize,
    edits: usize,
}

impl Count {
    fn ratio(&self) -> String {
        format!("{} / {}", self.failures, self.edits)
    }
}

#[derive(Default)]
struct Proof {
    total: Count,
    groups: [Count; GROUPS.len()],
    first: Option<(String, String)>,
}

impl Proof {
    fn check(&mut self, policy: Invalidation, doc: &str, old: &[usize], i: usize, j: usize, insert: &str) {
        let edited = format!("{}{insert}{}", &doc[..i], &doc[j..]);
        let left = inside_pair(&edited, i);
        let right = inside_pair(&edited, i + insert.len());
        let group = match (left, right) {
            (true, false) => 0,
            (false, true) => 1,
            (true, true) if !insert.is_empty() => 2,
            (true, true) => 3,
            (false, false) => 4,
        };
        let got = if policy.rebuilds(left, right) { scan(&edited) } else { splice(old, i, j, insert) };
        let want = expected(&edited);
        for count in [&mut self.total, &mut self.groups[group]] {
            count.edits += 1;
            count.failures += usize::from(got != want);
        }
        debug_assert_eq!(got != want, got.len() != want.len());
        if got != want && self.first.is_none() {
            self.first = Some((
                format!("{doc:?} [{i}, {j}) <- {insert:?}"),
                format!(
                    "For {edited:?}, the cache reports {got:?} ({} lines), a full scan gives {want:?} ({} lines)",
                    got.len(),
                    want.len()
                ),
            ));
        }
    }
}

fn prove(policy: Invalidation) -> Proof {
    let mut proof = Proof::default();
    let words: Vec<Vec<_>> = (0..=4).map(|len| words(len).collect()).collect();
    // Enumerating by total length first makes the first failure a shortest edit.
    for total in 0_usize..=7 {
        for len in total.saturating_sub(3)..=total.min(4) {
            for doc in &words[len] {
                let old = scan(doc);
                let valid = |start| (start..=len).filter(|&i| !inside_pair(doc, i));
                for i in valid(0) {
                    for j in valid(i) {
                        for insert in &words[total - len] {
                            proof.check(policy, doc, &old, i, j, insert);
                        }
                    }
                }
            }
        }
    }
    proof
}

fn report(doc: Document, proof: Option<&Proof>, base: Option<&Proof>) -> StudyCase {
    let mut case = StudyCase {
        study: "line-break".into(),
        id: doc.id,
        title: "Incremental line offsets".into(),
        headline: String::new(),
        status: StudyStatus::Unknown,
        scope: "Documents of length 0–4 and inserts of length 0–3 over CR, LF and x".into(),
        assumptions: vec!["One ordered edit with neither endpoint inside an existing CRLF pair".into()],
        source_digests: doc.source_digests,
        sites: doc.sites,
        summary_metrics: vec![],
        input: String::new(),
        observations: vec![],
        alternatives: vec![],
        interactive: None,
        coverage: String::new(),
        unknown_reason: doc.policy.err().map(String::from),
    };
    let Some(proof) = proof else { return case };
    case.coverage = format!("{} valid edits", proof.total.edits);
    case.summary_metrics.push(("Drifting edits".into(), proof.total.ratio()));
    for (name, count) in GROUPS.iter().zip(&proof.groups) {
        case.summary_metrics.push((name.to_string(), count.ratio()));
    }
    if let Some((input, observation)) = &proof.first {
        case.status = StudyStatus::Witness;
        case.input = input.clone();
        case.headline = format!("A new CRLF pair leaves a phantom line start in {} edits", proof.total.ratio());
        case.observations.push(observation.clone());
    } else {
        case.status = StudyStatus::ExhaustiveWithinScope;
        case.headline = format!("All {} edits agree with a full scan", proof.total.edits);
    }
    if let Some(base) = base {
        let change = match base.total.failures.cmp(&proof.total.failures) {
            std::cmp::Ordering::Less => "Regression",
            std::cmp::Ordering::Greater => "Improvement",
            std::cmp::Ordering::Equal => "Unchanged",
        };
        case.summary_metrics.push(("Diff vs base".into(), format!("{change}: {} -> {}", base.total.ratio(), proof.total.ratio())));
    }
    case
}

pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let docs = word_flow::line_break(program);
    if docs.is_empty() {
        return vec![];
    }
    let base: BTreeMap<_, _> = before.into_iter().flat_map(word_flow::line_break).filter_map(|d| Some((d.id, d.policy.ok()?))).collect();
    let mut proofs = BTreeMap::new();
    for doc in &docs {
        for &policy in doc.policy.iter().chain(base.get(&doc.id)) {
            proofs.entry(policy).or_insert_with(|| prove(policy));
        }
    }
    docs.into_iter()
        .map(|doc| {
            let proof = doc.policy.ok().and_then(|p| proofs.get(&p));
            let old = base.get(&doc.id).and_then(|p| proofs.get(p));
            report(doc, proof, old)
        })
        .collect()
}
