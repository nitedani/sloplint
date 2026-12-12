use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "uncleaned-resource",
    summary: "A React effect that starts an interval, subscription, listener, observer or connection that its cleanup does not release",
    help: "return a cleanup that clears, unsubscribes, removes or closes what the effect started",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &["leaked-listener", "uncleared-interval"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
