//! Compare the first source to abort at return and after each possible future transition.

use super::{StudyCase, StudyStatus};
use crate::front::study_missed_abort::{Composition, InitialCheck};
use crate::model::Program;
use serde::Serialize;

#[derive(Default, Serialize)]
struct Proof {
    total_histories: usize,
    failing_histories: usize,
    witness: Option<Witness>,
}

#[derive(Serialize)]
struct Witness {
    initially_aborted: Vec<bool>,
    future_events: Vec<usize>,
    expected_owner: Option<usize>,
    actual_owner: Option<usize>,
}

fn prove(check: InitialCheck) -> Proof {
    let mut proof = Proof::default();
    for count in 1..=2 {
        for mask in 0..1 << count {
            let initial: Vec<_> = (0..count).map(|i| mask & (1 << i) != 0).collect();
            // The only ordered subsets of two sources, shortest first. Each source can fire once.
            for events in [&[][..], &[0], &[1], &[0, 1], &[1, 0]] {
                if events.iter().all(|&i| initial.get(i) == Some(&false)) {
                    proof.total_histories += 1;
                    if let Some(witness) = replay(check, &initial, events) {
                        proof.failing_histories += 1;
                        proof.witness.get_or_insert(witness);
                    }
                }
            }
        }
    }
    proof
}

fn replay(check: InitialCheck, initial: &[bool], events: &[usize]) -> Option<Witness> {
    let mut listening = [false; 2];
    let mut actual = None;
    for (i, &aborted) in initial.iter().enumerate() {
        let forward = match check {
            InitialCheck::None => false,
            InitialCheck::ChecksAbortedAndStops | InitialCheck::ChecksAbortedWithoutStopping => aborted,
            InitialCheck::InvertedCheck => !aborted,
        };
        if forward {
            actual.get_or_insert(i);
            if check != InitialCheck::ChecksAbortedWithoutStopping {
                break;
            }
        } else {
            listening[i] = true;
        }
    }
    let mut expected = initial.iter().position(|&aborted| aborted);
    for step in 0..=events.len() {
        if actual != expected {
            return Some(Witness {
                initially_aborted: initial.to_vec(),
                future_events: events[..step].to_vec(),
                expected_owner: expected,
                actual_owner: actual,
            });
        }
        if let Some(&i) = events.get(step) {
            expected.get_or_insert(i);
            if listening[i] {
                actual.get_or_insert(i);
            }
        }
    }
    None
}

fn study(helper: &Composition, base: Option<InitialCheck>) -> StudyCase {
    let path = &helper.sites[0].path;
    let mut case = StudyCase {
        study: "missed-abort".into(),
        id: format!("missed-abort:{path}:{}", helper.name),
        title: format!("AbortSignal composition in {}", helper.name),
        headline: String::new(),
        status: StudyStatus::Unknown,
        scope: "One or two distinct native signals, observed at return and after every ordered subset of future aborts".into(),
        assumptions: vec!["Ordinary Error reasons, no timeout or manual unsubscribe. The first source to abort owns cancellation.".into()],
        source_digests: vec![(path.clone(), helper.digest.clone())],
        sites: helper.sites.clone(),
        summary_metrics: vec![],
        input: String::new(),
        observations: vec![],
        alternatives: vec![],
        interactive: None,
        coverage: String::new(),
        unknown_reason: helper.check.err().map(String::from),
    };
    let Ok(check) = helper.check else { return case };
    let proof = prove(check);
    let mut data = serde_json::json!(proof);
    data["initial_check"] = serde_json::json!(format!("{check:?}"));
    if let Some(previous) = base {
        data["diff_contrast"] =
            serde_json::json!({"base_failing": prove(previous).failing_histories, "head_failing": proof.failing_histories});
    }
    case.interactive = Some(data);
    case.coverage = format!("{} / {} histories disagree with the first abort", proof.failing_histories, proof.total_histories);
    case.summary_metrics =
        vec![("histories".into(), proof.total_histories.to_string()), ("failing_histories".into(), proof.failing_histories.to_string())];
    case.status = StudyStatus::ExhaustiveWithinScope;
    case.headline = case.coverage.clone();
    if let Some(w) = proof.witness {
        case.status = StudyStatus::Witness;
        let (input, outcome) = if w.initially_aborted[0] {
            case.observations.push("An abort listener receives no event for a signal that already aborted.".into());
            ("already-aborted", "returns a live signal instead of an aborted signal")
        } else {
            ("live", "returns an aborted signal instead of a live signal")
        };
        case.input = format!("one {input} input signal, no future events");
        case.headline = format!("{} {outcome} ({})", helper.name, case.coverage);
    }
    case
}

pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let mut cases = Vec::new();
    for file in &program.files {
        for helper in &file.abort_compositions {
            let previous = before.and_then(|base| {
                let helpers = &base.files[base.file(&file.path)?].abort_compositions;
                helpers.iter().find(|h| h.name == helper.name)?.check.ok()
            });
            cases.push(study(helper, previous));
        }
    }
    cases
}
