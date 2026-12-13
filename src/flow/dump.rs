//! A text form of lowered bodies, for `--dump-flow`: what the lowering made of a file, so a test can
//! pin each construct's shape and a person can read why an engine saw what it saw.

use crate::model::{AllocKind, CalleeRef, Claim, Const, FileFacts, FlowBody, Key, Local, Op, Piece, Program, Slot, Term, Test};
use std::fmt::Write;

/// The program's lowering counts, then each body of the files whose path ends with `path`.
pub fn dump(program: &Program, path: &str) -> String {
    let mut out = String::new();
    let bodies = || program.files.iter().flat_map(|f| f.flows.iter().flatten());
    let (ops, locals, blocks): (usize, usize, usize) =
        (bodies().map(|b| b.ops.len()).sum(), bodies().map(|b| b.locals.len()).sum(), bodies().map(|b| b.blocks.len()).sum());
    let reachable: usize = bodies().map(|b| b.order.len()).sum();
    let _ = writeln!(
        out,
        "lowered {} opaque {} ops {ops} locals {locals} blocks {blocks} reachable {reachable}",
        program.flow.lowered, program.flow.opaque
    );
    library(&mut out, program, path);
    for facts in program.files.iter().filter(|f| !path.is_empty() && f.path.as_str().ends_with(path)) {
        let _ = writeln!(out, "== {}", facts.path);
        for (index, body) in facts.flows.iter().enumerate() {
            if let Some(body) = body {
                function(&mut out, facts, index, body);
            }
        }
    }
    out
}

/// What was read of `node_modules`, then each library file whose path ends with `path` and the summary
/// of each function of it a demanded export reaches.
fn library(out: &mut String, program: &Program, path: &str) {
    let library = &program.installed.library;
    let _ = writeln!(
        out,
        "libraries demanded {} packages {} exports, summarized {} packages {} exports, files {}, truncated {}",
        library.packages_demanded,
        library.demanded,
        library.packages_summarized,
        library.summarized,
        library.files_loaded,
        if library.truncated { "yes" } else { "no" }
    );
    for ((file, import), names) in &library.entries {
        for (name, id) in names {
            let (lib, index) = library.functions[*id];
            let specifier = &program.files[*file].imports[*import].specifier;
            let callee = library.files[lib].functions[index].name.as_deref().unwrap_or("<anonymous>");
            let _ = writeln!(out, "entry {} {specifier} {name} -> {} {callee}", program.files[*file].path, library.files[lib].path);
        }
    }
    let first = |lib: usize| library.functions.partition_point(|(f, _)| *f < lib);
    for (lib, facts) in library.files.iter().enumerate().filter(|(_, f)| !path.is_empty() && f.path.as_str().ends_with(path)) {
        let _ = writeln!(out, "== lib {}", facts.path);
        for (index, function) in facts.functions.iter().enumerate().filter(|(i, _)| facts.flows[*i].is_some()) {
            let summary = &library.summaries[first(lib) + index];
            let params: Vec<String> = summary.params.iter().map(|p| format!("{:?}", p.mutates.kind).to_lowercase()).collect();
            let _ = writeln!(
                out,
                "summary {} #{index} {:?} params [{}] returns {:?} throws {}",
                function.name.as_deref().unwrap_or("<anonymous>"),
                summary.trust,
                params.join(" "),
                summary.ret.origin,
                if summary.throws.may() { "may" } else { "never" },
            );
        }
    }
}

fn function(out: &mut String, facts: &FileFacts, index: usize, body: &FlowBody) {
    let name = facts.functions[index].name.as_deref().unwrap_or("<anonymous>");
    let opaque = if body.opaque { " opaque" } else { "" };
    let _ = writeln!(out, "fn {name} #{index} params {} locals {}{opaque}", body.params, body.locals.len());
    let order: Vec<String> = body.order.iter().map(|(b, head)| format!("b{b}{}", if *head { "*" } else { "" })).collect();
    let _ = writeln!(out, "  order {}", order.join(" "));
    let text = Text { facts, index };
    for (id, block) in body.blocks.iter().enumerate() {
        let unwind = block.unwind.map(|u| format!(" unwind b{u}")).unwrap_or_default();
        let _ = writeln!(out, "  b{id}{unwind}");
        for (_, op) in body.block_ops(id as u32) {
            let _ = writeln!(out, "    {}", text.op(op));
        }
        let _ = writeln!(out, "    {}", text.term(&block.term));
    }
}

struct Text<'a> {
    facts: &'a FileFacts,
    index: usize,
}

fn l(local: Local) -> String {
    format!("%{local}")
}

impl Text<'_> {
    fn atom(&self, atom: u32) -> &str {
        &self.facts.atoms[atom as usize]
    }

    fn key(&self, key: &Key) -> String {
        match key {
            Key::Static(a) => format!(".{}", self.atom(*a)),
            Key::Index(i) => format!("[{i}]"),
            Key::Dynamic(k) => format!("[{}]", l(*k)),
        }
    }

    fn slot(&self, slot: &Slot) -> String {
        match slot {
            Slot::Module(a) => format!("module {}", self.atom(*a)),
            Slot::Captured { function, local } => format!("captured #{function} {}", l(*local)),
            Slot::Global(a) => format!("global {}", self.atom(*a)),
            Slot::Import { import, name } => format!("import {import} {}", self.atom(*name)),
        }
    }

    fn constant(&self, value: &Const) -> String {
        match value {
            Const::Undefined => "undefined".into(),
            Const::Null => "null".into(),
            Const::Bool(b) => b.to_string(),
            Const::Number(n) => n.to_string(),
            Const::BigInt(a) => format!("{}n", self.atom(*a)),
            Const::String(a) => format!("{:?}", self.atom(*a)),
        }
    }

    fn op(&self, op: &Op) -> String {
        match op {
            Op::Const { to, value } => format!("{} = const {}", l(*to), self.constant(value)),
            Op::Alloc { to, kind, .. } => {
                let kind = match kind {
                    AllocKind::Object => "object".to_string(),
                    AllocKind::Array => "array".to_string(),
                    AllocKind::Class => "class".to_string(),
                    AllocKind::Regex(r) => format!("regex /{}/", self.facts.regexes[*r as usize].pattern),
                    AllocKind::Jsx => "jsx".to_string(),
                };
                format!("{} = alloc {kind}", l(*to))
            }
            Op::Copy { to, from } => format!("{} = {}", l(*to), l(*from)),
            Op::Load { to, base, key } => format!("{} = {}{}", l(*to), l(*base), self.key(key)),
            Op::Store { base, key, from } => format!("{}{} = {}", l(*base), self.key(key), l(*from)),
            Op::Delete { to, base, key } => format!("{} = delete {}{}", l(*to), l(*base), self.key(key)),
            Op::LoadOuter { to, slot } => format!("{} = load {}", l(*to), self.slot(slot)),
            Op::StoreOuter { slot, from } => format!("store {} = {}", self.slot(slot), l(*from)),
            Op::Unary { to, op, a } => format!("{} = {op:?} {}", l(*to), l(*a)),
            Op::Binary { to, op, a, b } => format!("{} = {} {op:?} {}", l(*to), l(*a), l(*b)),
            Op::Concat { to, parts } => {
                let parts: Vec<String> = parts
                    .iter()
                    .map(|p| match p {
                        Piece::Text(a) => format!("{:?}", self.atom(*a)),
                        Piece::Hole(h) => l(*h),
                    })
                    .collect();
                format!("{} = concat {}", l(*to), parts.join(" "))
            }
            Op::Spread { to, from, shallow } => format!("{} = spread{} {}", l(*to), if *shallow { " shallow" } else { "" }, l(*from)),
            Op::Call { to, callee, this, args, new, .. } => {
                let callee = match callee {
                    CalleeRef::Site(s) => format!("site {}", self.facts.functions[self.index].calls[*s as usize].name),
                    CalleeRef::Member { key } => format!("member {}", self.atom(*key)),
                    CalleeRef::Global(a) => format!("global {}", self.atom(*a)),
                    CalleeRef::Value(v) => format!("value {}", l(*v)),
                };
                let this = this.map(|t| format!(" this {}", l(t))).unwrap_or_default();
                let args: Vec<String> = args.iter().map(|a| format!("{}{}", if a.spread { "..." } else { "" }, l(a.value))).collect();
                format!("{} = {}call {callee}{this}({})", l(*to), if *new { "new " } else { "" }, args.join(", "))
            }
            Op::Await { to, of } => format!("{} = await {}", l(*to), l(*of)),
            Op::Yield { to, of, delegate } => {
                format!("{} = yield{} {}", l(*to), if *delegate { "*" } else { "" }, of.map(l).unwrap_or_default())
            }
            Op::Iterate { to, of, keys } => format!("{} = {} {}", l(*to), if *keys { "key of" } else { "next of" }, l(*of)),
            Op::Closure { to, function } => format!("{} = closure #{function}", l(*to)),
            Op::Assert { to, from, claim } => {
                let claim = match claim {
                    Claim::NonNull => "!".to_string(),
                    Claim::As(tag) => format!("as {tag:?}"),
                    Claim::Const => "as const".to_string(),
                    Claim::Satisfies => "satisfies".to_string(),
                };
                format!("{} = {} {claim}", l(*to), l(*from))
            }
            Op::Catch { to } => format!("{} = catch", l(*to)),
        }
    }

    fn term(&self, term: &Term) -> String {
        match term {
            Term::Goto(b) => format!("goto b{b}"),
            Term::Branch { on, test, then, otherwise } => {
                let test = match test {
                    Test::Truthy => "truthy".to_string(),
                    Test::Nullish => "nullish".to_string(),
                    Test::Null => "null".to_string(),
                    Test::Undefined => "undefined".to_string(),
                    Test::Eq { other, strict } => format!("{} {}", if *strict { "===" } else { "==" }, l(*other)),
                    Test::TypeOf(a) => format!("typeof {:?}", self.atom(*a)),
                    Test::InstanceOf(c) => format!("instanceof {}", l(*c)),
                    Test::In { key } => format!("has {}", l(*key)),
                    Test::Compare(cmp, other) => format!("{cmp:?} {}", l(*other)),
                    Test::Call(at) => format!("call @{at}"),
                    Test::More => "more".to_string(),
                };
                format!("branch {} {test} ? b{then} : b{otherwise}", l(*on))
            }
            Term::Return(value) => format!("return {}", value.map(l).unwrap_or_default()).trim_end().to_string(),
            Term::Throw(value) => format!("throw {}", l(*value)),
            Term::Unreachable => "unreachable".to_string(),
        }
    }
}
