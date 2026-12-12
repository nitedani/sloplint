use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "god-module",
    summary: "A source file of 600 or more code lines and 25 or more top-level functions that holds several groups of them that never call each other, or exports 15 or more",
    help: "move each group of functions that call each other into a module of its own",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &["low-cohesion-module"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
