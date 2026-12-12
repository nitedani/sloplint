//! Resolves calls to the functions they reach and summarizes what each function does through
//! everything it calls. A function's own effects include those of functions written inside it:
//! a callback passed to `waitFor` or `forEach` runs as part of it.

use super::link::Linker;
use crate::finding::Span;
use crate::model::{BodyShape, CallGraph, Callee, Effects, FileFacts, FileId, FunctionId, Owner, Summary};
use crate::rules::lexicon;
use std::collections::BTreeMap;

pub fn graph(files: &[FileFacts], linker: &Linker) -> CallGraph {
    let mut graph = CallGraph::default();
    // Per file, the id of its first function.
    let mut first = Vec::with_capacity(files.len());
    let mut exported: BTreeMap<(FileId, &str), usize> = BTreeMap::new();
    for (file, facts) in files.iter().enumerate() {
        first.push(graph.functions.len());
        for (index, function) in facts.functions.iter().enumerate() {
            graph.functions.push((file, index));
            exported.extend(function.exported_as.iter().map(|name| ((file, name.as_str()), index)));
        }
    }
    let id = |file: FileId, index: usize| first[file] + index;
    let resolve = |file: FileId, caller: usize, callee: &Callee| -> Option<FunctionId> {
        let facts = &files[file];
        let index = match callee {
            Callee::Local(index) => Some(*index),
            Callee::Import { import, name } => {
                let (declaring, name) = linker.declared(file, *import, name)?;
                return exported.get(&(declaring, name)).map(|index| id(declaring, *index));
            }
            Callee::This(method) => {
                let class = ancestry(facts, caller).find_map(|f| facts.functions[f].class.as_ref())?;
                let methods = facts.functions.iter().enumerate();
                methods.filter(|(_, f)| f.class.as_ref() == Some(class) && f.name.as_ref() == Some(method)).map(|(i, _)| i).next()
            }
            Callee::Method { class, name } => return method(files, linker, linker.type_decl(file, class)?, name, 0).map(|(f, i)| id(f, i)),
            Callee::Unknown => None,
        };
        index.map(|index| id(file, index))
    };
    for (file, index) in graph.functions.clone() {
        let function = &files[file].functions[index];
        graph.targets.push(function.calls.iter().map(|c| resolve(file, index, &c.callee)).collect());
        graph.forwards.push(match &function.body {
            BodyShape::Forward { callee, .. } => resolve(file, index, callee),
            BodyShape::Other => None,
        });
        let mut inner = vec![id(file, index)];
        let facts = &files[file];
        let mut inline = vec![index];
        for (i, f) in facts.functions.iter().enumerate().skip(index + 1) {
            if f.inline && f.parent.is_some_and(|p| inline.contains(&p)) {
                inline.push(i);
                inner.push(id(file, i));
            }
        }
        graph.inner.push(inner);
    }
    let own: Vec<Effects> = (0..graph.functions.len()).map(|id| own_effects(files, &graph, id)).collect();
    let callees: Vec<Vec<FunctionId>> = (0..graph.functions.len())
        .map(|id| graph.inner[id].iter().flat_map(|g| graph.targets[*g].iter().flatten().copied()).collect())
        .collect();
    let mut callers: Vec<Vec<FunctionId>> = vec![Vec::new(); graph.functions.len()];
    for (caller, targets) in callees.iter().enumerate() {
        for callee in targets {
            callers[*callee].push(caller);
        }
    }
    // Least fixed point: effects only grow, so cycles and recursion settle on their own.
    let mut effects = own.clone();
    let mut queue: Vec<FunctionId> = (0..graph.functions.len()).collect();
    while let Some(callee) = queue.pop() {
        for caller in &callers[callee] {
            let joined = effects[*caller].with(effects[callee]);
            if joined != effects[*caller] {
                effects[*caller] = joined;
                queue.push(*caller);
            }
        }
    }
    graph.summaries =
        (0..graph.functions.len()).map(|id| Summary { effects: effects[id], forwards_to: forwards_to(files, &graph, id) }).collect();
    graph
}

/// Method `name` of a class, or of the classes it extends.
fn method(files: &[FileFacts], linker: &Linker, (file, class): (FileId, usize), name: &str, depth: usize) -> Option<(FileId, usize)> {
    const MAX_DEPTH: usize = 8;
    let decl = &files[file].types[class];
    let own = files[file].functions.iter().position(|f| f.class.as_ref() == Some(&decl.name) && f.name.as_deref() == Some(name));
    match own {
        Some(index) => Some((file, index)),
        None if depth < MAX_DEPTH => {
            let parent = decl.extends.first().and_then(|r| linker.type_decl(file, r))?;
            method(files, linker, parent, name, depth + 1)
        }
        None => None,
    }
}

/// The function itself, then each function it is written in, innermost first.
fn ancestry(facts: &FileFacts, index: usize) -> impl Iterator<Item = usize> + '_ {
    std::iter::successors(Some(index), |i| facts.functions[*i].parent)
}

fn own_effects(files: &[FileFacts], graph: &CallGraph, id: FunctionId) -> Effects {
    let mut effects = Effects::default();
    for inner in &graph.inner[id] {
        let (file, index) = graph.functions[*inner];
        let function = &files[file].functions[index];
        let calls = function.calls.iter().zip(&graph.targets[*inner]);
        if function.calls.iter().any(|c| lexicon::asserts(&c.name, c.root.as_deref())) {
            effects = effects.with(Effects::ASSERTS);
        }
        // A resolved callee that retries shows in its own summary, not here.
        if function.retry_loop || calls.into_iter().any(|(c, target)| target.is_none() && lexicon::retries(&c.name)) {
            effects = effects.with(Effects::RETRIES);
        }
    }
    effects
}

/// A write to state a function does not own.
pub struct NonlocalWrite {
    pub span: Span,
    pub text: String,
}

/// Writes to state the function does not own, by itself or by a callback that runs as part of
/// it, outside a lazy cache filling itself.
pub fn nonlocal_writes(files: &[FileFacts], graph: &CallGraph, id: FunctionId) -> Vec<NonlocalWrite> {
    let (file, outer) = graph.functions[id];
    let facts = &files[file];
    let depth = |index: usize| ancestry(facts, index).count();
    let nonlocal = |inner: usize, owner: Owner| match owner {
        Owner::This | Owner::Module | Owner::Global => true,
        // A callback's own parameter is an element it was handed, not the caller's argument.
        Owner::Param => inner == outer,
        Owner::Captured(declaring) => depth(declaring) < depth(outer),
        Owner::Local | Owner::NoReceiver => false,
    };
    let mut out = Vec::new();
    for inner in &graph.inner[id] {
        let index = graph.functions[*inner].1;
        let function = &facts.functions[index];
        for write in function.writes.iter().filter(|w| !w.memo_guarded && nonlocal(index, w.target)) {
            out.push(NonlocalWrite { span: write.span, text: write.text.clone() });
        }
        for call in function.calls.iter().filter(|c| !c.memo_guarded && lexicon::mutates(&c.name) && nonlocal(index, c.receiver)) {
            out.push(NonlocalWrite { span: call.span, text: format!("{}()", call.name) });
        }
    }
    out
}

/// Where a chain of forwarders that pass their parameters on unchanged ends.
fn forwards_to(files: &[FileFacts], graph: &CallGraph, id: FunctionId) -> Option<FunctionId> {
    let verbatim = |f: FunctionId| {
        let (file, index) = graph.functions[f];
        matches!(files[file].functions[index].body, BodyShape::Forward { args_verbatim: true, .. })
    };
    let mut seen = vec![id];
    let mut current = graph.forwards[id].filter(|_| verbatim(id))?;
    while verbatim(current)
        && let Some(next) = graph.forwards[current]
    {
        if seen.contains(&next) {
            break;
        }
        seen.push(current);
        current = next;
    }
    Some(current)
}
