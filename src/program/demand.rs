//! Per function, the sites that feed it: the calls that target it and the JSX elements that render it.

use super::link::Linker;
use crate::model::{Callee, Demand, FileId, FunctionId, Program};
use std::collections::BTreeMap;

/// Every function's sites, closed or not; a function that is no component can have open
/// render sites, the uses that pass it on.
pub fn index(program: &Program) -> Demand {
    #[cfg(test)]
    super::passes::ran("demand");
    let functions = program.calls.functions.len();
    let mut callers = vec![Vec::new(); functions];
    for (caller, targets) in program.calls.targets.iter().enumerate() {
        for (call, target) in targets.iter().enumerate() {
            if let Some(target) = target {
                callers[*target].push((caller, call));
            }
        }
    }
    let mut renders = vec![Vec::new(); functions];
    let components = Components::new(program);
    for (file, facts) in program.files.iter().enumerate() {
        for (index, render) in facts.renders.iter().enumerate() {
            if let Some(function) = components.function(file, &render.component) {
                renders[function].push((file, index));
            }
        }
    }
    Demand { callers, renders }
}

/// Resolves the name a JSX tag or a passed-on use gives to the function it means.
struct Components<'p> {
    linker: Linker<'p>,
    /// Per file, the id of its first function.
    first: Vec<FunctionId>,
    exported: BTreeMap<(FileId, &'p str), usize>,
}

impl<'p> Components<'p> {
    fn new(program: &'p Program) -> Self {
        let mut first = Vec::with_capacity(program.files.len());
        let mut exported = BTreeMap::new();
        let mut next = 0;
        for (file, facts) in program.files.iter().enumerate() {
            first.push(next);
            next += facts.functions.len();
            for (index, function) in facts.functions.iter().enumerate() {
                exported.extend(function.exported_as.iter().map(|name| ((file, name.as_str()), index)));
            }
        }
        Components { linker: program.linker(), first, exported }
    }

    fn function(&self, file: FileId, callee: &Callee) -> Option<FunctionId> {
        match callee {
            Callee::Local(index) => Some(self.first[file] + index),
            Callee::Import { import, name } => {
                let (declaring, name) = self.linker.declared(file, *import, name)?;
                self.exported.get(&(declaring, name)).map(|index| self.first[declaring] + index)
            }
            _ => None,
        }
    }
}
