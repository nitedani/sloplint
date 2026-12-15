//! Extract a shared walk and check the actual three-file patch independently of synthesis.
use super::length_unit::{compute_import_insert, relative_specifier, relative_specifier_points_to};
use super::{TextReplacement, contains_ident, newline, with_semantic};
use crate::front::issue_path::walks;
use crate::model::{FileId, IssueWalk, PathSource, Program, RepoPath};
use crate::plan::patch::Patch;
use crate::rules::length_unit::is_public_export_path;
use crate::workspace;
use oxc_ast::AstKind;
use oxc_ast::ast::*;
use oxc_span::GetSpan;

fn helper_path(program: &Program, a: &RepoPath, b: &RepoPath) -> Option<RepoPath> {
    let package = |p: &RepoPath| program.workspace.package_of(p).map_or("", |pkg| pkg.dir.as_str());
    if package(a) != package(b) || ![a, b].iter().all(|p| p.as_str().ends_with(".ts")) {
        return None;
    }
    let mut dir = workspace::parent(a.as_str());
    while !b.is_under(dir) {
        dir = workspace::parent(dir);
    }
    let path = RepoPath::new(workspace::join(dir, "issuePath.ts")?);
    if program.snapshot.paths().contains(&path) || is_public_export_path(program, package(a), &path) {
        return None;
    }
    Some(path)
}

pub(crate) fn synthesize(program: &Program, members: [(FileId, &IssueWalk); 2]) -> Option<(Vec<TextReplacement>, RepoPath, String)> {
    let [a, b] = members.map(|(file, _)| &program.files[file].path);
    let path = helper_path(program, a, b)?;
    let mut edits = Vec::new();
    for (file, w) in members {
        let facts = &program.files[file];
        let src = program.snapshot.text(&facts.path)?;
        if contains_ident(src, "recordIssue") {
            return None;
        }
        let style = facts.imports.iter().find(|i| i.specifier.starts_with('.')).map_or("", |i| i.specifier.as_str());
        let spec = relative_specifier(&facts.path, &path, style);
        let import = format!("import {{ recordIssue }} from \"{spec}\";");
        let (start, text) = compute_import_insert(&facts.path, src, &import, newline(src))?;
        edits.push(TextReplacement { file, start, end: start, text });
        let text = format!("recordIssue({}, () => {}, {}, {});", w.root, w.path, w.issue, w.mapper);
        edits.push(TextReplacement { file, start: w.span.start, end: w.span.end, text });
    }
    let field = &members[0].1.errors;
    let helper = format!(
        r#"type Branch = {{ {field}: unknown[] }};

export function recordIssue<I>(root: Branch, path: () => readonly PropertyKey[], issue: I, mapper: (issue: I) => unknown): void {{
  let curr = root;
  let i: number = 0;
  while (i < path().length) {{
    const key = path()[i];
    const terminal = i === path().length - 1;
    const slot: {{ value?: Branch }} | undefined = Object.getOwnPropertyDescriptor(curr, key);
    let child = slot?.value;
    if (!child) {{
      child = {{ {field}: [] }};
      Object.defineProperty(curr, key, {{ value: child, writable: true, enumerable: true, configurable: true }});
    }}
    curr = child;
    if (terminal) curr.{field}.push(mapper(issue));
    i++;
  }}
}}
"#
    );
    Some((edits, path, helper))
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct IssueComparison {
    pub rows: usize,
    pub different_rows: usize,
    pub histories: [usize; 2],
    pub different_histories: usize,
}

pub fn verify_composed_patch(program: &Program, patch: &Patch) -> bool {
    compare_patch(program, patch).is_some_and(|c| c.different_rows == 0 && c.different_histories == 0)
}

/// Unsupported syntax, a disconnected helper or an unrelated edit invalidates the entire proof.
pub fn compare_patch(program: &Program, patch: &Patch) -> Option<IssueComparison> {
    if patch.files.len() != 3 {
        return None;
    }
    for op in &patch.ops {
        use crate::plan::patch::FileOp;
        let (FileOp::Create(path, _) | FileOp::Replace(path, _, _)) = op else { return None };
        if !patch.files.iter().any(|f| f.path == *path) {
            return None;
        }
    }
    let after = patch.apply(&program.snapshot).ok()?;
    let mut callers = Vec::new();
    let mut leaf = None;
    for change in &patch.files {
        if program.snapshot.text(&change.path).is_some() {
            callers.push(&change.path);
        } else {
            leaf = Some(&change.path);
        }
    }
    let [a, b] = callers.as_slice() else { return None };
    let leaf = leaf?;
    if &helper_path(program, a, b)? != leaf {
        return None;
    }
    let mut original = Vec::new();
    for path in callers {
        let before = program.snapshot.text(path)?;
        let sites = with_semantic(path, before, |_, sem| walks(sem, before))?;
        let [walk] = sites.as_slice() else { return None };
        if !walk.shareable() || contains_ident(before, "recordIssue") {
            return None;
        }
        check_caller(path, leaf, before, after.text(path)?, walk)?;
        original.push(walk.clone());
    }
    if original[0].source == original[1].source || original[0].errors != original[1].errors {
        return None;
    }
    let ops = read_helper(leaf, after.text(leaf)?, &original[0].errors)?;
    let mut comparison = IssueComparison::default();
    for walk in original {
        compare_route(walk.source, ops, &mut comparison);
    }
    Some(comparison)
}

fn check_caller(path: &RepoPath, leaf: &RepoPath, before: &str, after: &str, w: &IssueWalk) -> Option<()> {
    with_semantic(path, after, |ast, sem| {
        let import = ast.body.iter().find_map(|s| {
            let Statement::ImportDeclaration(d) = s else { return None };
            let [ImportDeclarationSpecifier::ImportSpecifier(spec)] = d.specifiers.as_ref()?.as_slice() else { return None };
            if spec.local.name != "recordIssue"
                || spec.import_kind.is_type()
                || d.import_kind.is_type()
                || spec.imported.identifier_name()?.as_str() != "recordIssue"
                || d.with_clause.is_some()
                || !relative_specifier_points_to(path, d.source.value.as_str()?, leaf)
                || d.source.value.as_str()? != relative_specifier(path, leaf, d.source.value.as_str()?)
            {
                return None;
            }
            Some((d, spec.local.symbol_id.get()?))
        })?;
        let (decl, symbol) = import;
        let mut refs = sem.scoping().get_resolved_references(symbol);
        let reference = refs.next()?;
        if refs.next().is_some() {
            return None;
        }
        let AstKind::CallExpression(c) = sem.nodes().parent_kind(reference.node_id()) else { return None };
        let AstKind::ExpressionStatement(s) = sem.nodes().parent_kind(c.node_id.get()) else { return None };
        let [
            Argument::Identifier(root),
            Argument::ArrowFunctionExpression(thunk),
            Argument::Identifier(issue),
            Argument::Identifier(mapper),
        ] = c.arguments.as_slice()
        else {
            return None;
        };
        if c.optional
            || root.name.as_str() != w.root
            || issue.name.as_str() != w.issue
            || mapper.name.as_str() != w.mapper
            || thunk.r#async
            || !thunk.params.items.is_empty()
            || thunk.params.rest.is_some()
            || thunk.body.as_expression()?.span().source_text(after) != w.path
        {
            return None;
        }
        // Recover the exact preimage after undoing the two AST deltas, including the import newline.
        let nl = newline(before);
        let (start, end) = (decl.span.start as usize, decl.span.end as usize);
        let prefix = after.get(..start)?;
        let between = after.get(end..s.span.start as usize)?;
        let old_prefix = before.get(..w.span.start as usize)?;
        let same_prefix = between.strip_prefix(nl).is_some_and(|rest| format!("{prefix}{rest}") == old_prefix)
            || prefix.strip_suffix(nl).is_some_and(|rest| format!("{rest}{between}") == old_prefix);
        (same_prefix && after.get(s.span.end as usize..)? == before.get(w.span.end as usize..)?).then_some(())
    })?
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Index {
    Cursor,
    Zero,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Insert {
    Append,
    Prepend,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mapping {
    Terminal,
    Eager,
}
#[derive(Clone, Copy)]
struct Operations {
    index: Index,
    insert: Insert,
    mapping: Mapping,
}

// The leaf has no ambient dependencies. Accept only the complete effect grammar, including the loop boundary.
fn read_helper(path: &RepoPath, text: &str, field: &str) -> Option<Operations> {
    with_semantic(path, text, |ast, _| {
        let [Statement::TSTypeAliasDeclaration(alias), Statement::ExportDeclaration(export)] = ast.body.as_slice() else {
            return None;
        };
        let Declaration::FunctionDeclaration(f) = &export.declaration else { return None };
        let body = f.body.as_ref()?;
        let [cursor, index, Statement::WhileStatement(w)] = body.statements.as_slice() else { return None };
        if !ast.directives.is_empty()
            || !body.directives.is_empty()
            || ast.hashbang.is_some()
            || alias.span.source_text(text) != format!("type Branch = {{ {field}: unknown[] }};")
            || text.get(export.span.start as usize..body.span.start as usize)?.trim()
                != "export function recordIssue<I>(root: Branch, path: () => readonly PropertyKey[], issue: I, mapper: (issue: I) => unknown): void"
            || cursor.span().source_text(text) != "let curr = root;"
            || index.span().source_text(text) != "let i: number = 0;"
            || w.test.span().source_text(text) != "i < path().length"
        {
            return None;
        }
        let Statement::BlockStatement(block) = &w.body else { return None };
        let [key, terminal, slot, child, Statement::IfStatement(missing), advance, store @ .., inc] = block.body.as_slice() else {
            return None;
        };
        let Statement::BlockStatement(init) = &missing.consequent else { return None };
        let [allocate, define] = init.body.as_slice() else { return None };
        let src = |s: &Statement<'_>| s.span().source_text(text);
        if src(terminal) != "const terminal = i === path().length - 1;"
            || src(slot) != "const slot: { value?: Branch } | undefined = Object.getOwnPropertyDescriptor(curr, key);"
            || src(child) != "let child = slot?.value;"
            || missing.test.span().source_text(text) != "!child"
            || missing.alternate.is_some()
            || src(allocate) != format!("child = {{ {field}: [] }};")
            || src(define) != "Object.defineProperty(curr, key, { value: child, writable: true, enumerable: true, configurable: true });"
            || src(advance) != "curr = child;"
            || src(inc) != "i++;"
        {
            return None;
        }
        let index = match src(key) {
            "const key = path()[i];" => Index::Cursor,
            "const key = path()[0];" => Index::Zero,
            _ => return None,
        };
        let (mapping, arg, insert) = match store {
            [s] => (Mapping::Terminal, "mapper(issue)", src(s)),
            [map, s] if src(map) == "const mapped = mapper(issue);" => (Mapping::Eager, "mapped", src(s)),
            _ => return None,
        };
        let insert = if insert == format!("if (terminal) curr.{field}.push({arg});") {
            Insert::Append
        } else if insert == format!("if (terminal) curr.{field}.unshift({arg});") {
            Insert::Prepend
        } else {
            return None;
        };
        Some(Operations { index, insert, mapping })
    })?
}

#[derive(Debug, PartialEq, Eq)]
enum Effect {
    Length(PathSource),
    Read(PathSource, Index),
    Select,
    CreateDataProperty,
    LoadMethod,
    Map,
    Throw,
    Store(Insert),
    Increment,
}

fn effects(source: PathSource, ops: Operations, terminal: bool, present: bool, throws: bool) -> Vec<Effect> {
    use Effect::*;
    let mut row = vec![Length(source), Read(source, ops.index), Length(source), if present { Select } else { CreateDataProperty }];
    if terminal && ops.mapping == Mapping::Terminal {
        row.push(LoadMethod);
    }
    if terminal || ops.mapping == Mapping::Eager {
        row.push(Map);
        if throws {
            row.push(Throw);
            return row;
        }
    }
    if terminal {
        if ops.mapping == Mapping::Eager {
            row.push(LoadMethod);
        }
        row.push(Store(ops.insert));
    }
    row.push(Increment);
    row
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Key {
    A,
    B,
    ValueOf,
    NumberZero,
    StringZero,
    Symbol,
}

#[derive(Default, Debug, PartialEq, Eq)]
struct Observation {
    calls: Vec<usize>,
    exception: Option<usize>,
    // Parent index, canonical property key and messages, in creation order.
    nodes: Vec<(usize, Option<Key>, Vec<usize>)>,
}

fn run(ops: Operations, paths: &[&[Key]], throw_at: Option<usize>) -> Observation {
    let mut out = Observation::default();
    out.nodes.push((0, None, Vec::new()));
    for (issue, path) in paths.iter().enumerate() {
        let mut cursor = 0;
        if path.is_empty() {
            out.calls.push(issue);
            out.nodes[0].2.push(issue);
        }
        for (i, &segment) in path.iter().enumerate() {
            let key = if ops.index == Index::Zero { path[0] } else { segment };
            let key = if key == Key::NumberZero { Key::StringZero } else { key };
            cursor = out.nodes.iter().position(|(parent, k, _)| *parent == cursor && *k == Some(key)).unwrap_or_else(|| {
                out.nodes.push((cursor, Some(key), Vec::new()));
                out.nodes.len() - 1
            });
            let terminal = i + 1 == path.len();
            if terminal || ops.mapping == Mapping::Eager {
                out.calls.push(issue);
                if throw_at == Some(issue) {
                    break;
                }
            }
            if terminal {
                let messages = &mut out.nodes[cursor].2;
                match ops.insert {
                    Insert::Append => messages.push(issue),
                    Insert::Prepend => messages.insert(0, issue),
                }
            }
        }
        if throw_at == Some(issue) {
            out.exception = Some(issue);
            out.nodes.clear();
            break;
        }
    }
    out
}

fn compare_route(source: PathSource, ops: Operations, result: &mut IssueComparison) {
    let old = Operations { index: Index::Cursor, insert: Insert::Append, mapping: Mapping::Terminal };
    for present in [false, true] {
        for terminal in [false, true] {
            for throws in [false, true] {
                result.rows += 1;
                if effects(source, old, terminal, present, throws) != effects(source, ops, terminal, present, throws) {
                    result.different_rows += 1;
                }
            }
        }
    }
    let mut keys = vec![Key::A, Key::B, Key::ValueOf, Key::NumberZero, Key::StringZero];
    let route = usize::from(source == PathSource::Copied);
    if route == 1 {
        keys.push(Key::Symbol);
    }
    let mut paths = vec![vec![]];
    for &a in &keys {
        paths.push(vec![a]);
        for &b in &keys {
            paths.push(vec![a, b]);
        }
    }
    let mut compare = |history: &[&[Key]]| {
        for throw_at in std::iter::once(None).chain((0..history.len()).map(Some)) {
            result.histories[route] += 1;
            if run(old, history, throw_at) != run(ops, history, throw_at) {
                result.different_histories += 1;
            }
        }
    };
    for first in &paths {
        compare(&[first]);
        for second in &paths {
            compare(&[first, second]);
        }
    }
}
