//! Recover a ternary tree's field roles from its exported operations and check the path copies.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use crate::study::StudySite;
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentExpression, AssignmentOperator, AssignmentTarget, BinaryOperator, ChainElement, Declaration, Expression,
    ForStatement, ForStatementInit, FormalParameters, IdentifierReference, LogicalOperator, ObjectPropertyKind, SimpleAssignmentTarget,
    Statement, UnaryOperator, UpdateOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{Scoping, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::BTreeMap;

pub(crate) struct Pruning {
    pub name: String,
    pub digest: String,
    pub sites: Vec<StudySite>,
    pub mask: Option<u8>,
}

type Expr<'a> = &'a Expression<'a>;
type Block<'a> = &'a [Statement<'a>];
type Fields<'a> = BTreeMap<&'a str, Expr<'a>>;

struct Operation<'a> {
    name: &'a str,
    params: Vec<SymbolId>,
    body: Block<'a>,
    wrapper: Option<SymbolId>,
}

enum Rebuild {
    Keep,
    Prune(u8),
}

struct Shape<'a> {
    root: &'a str,
    letter: &'a str,
    count: &'a str,
    value: &'a str,
    edges: [&'a str; 3],
}

#[derive(Clone, Copy)]
struct Path {
    nodes: SymbolId,
    directions: SymbolId,
}

struct Walk<'a> {
    tree: SymbolId,
    key: SymbolId,
    node: SymbolId,
    cursor: SymbolId,
    letter: &'a str,
    character: SymbolId,
    branches: [Block<'a>; 3],
    terminal: Block<'a>,
    span: Span,
}

struct Context<'a> {
    scope: &'a Scoping,
}

pub(crate) fn extract_program(program: &Program) -> Vec<Pruning> {
    let mut result = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !["while", "for", "push", "undefined", "--", "?"].iter().all(|token| text.contains(token)) {
            continue;
        }
        let path = file.path.as_str();
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, text, SourceType::from_path(path).unwrap_or_default()).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
        let cx = Context { scope: semantic.scoping() };
        let operations: Vec<_> = parsed.program.body.iter().filter_map(|s| cx.operation(s)).collect();
        let lines = LineIndex::new(text);
        let site = |span: Span, label: &str| {
            let loc = lines.span(span.start, span.end);
            StudySite {
                path: path.into(),
                line: loc.line,
                column: loc.column,
                label: label.into(),
                excerpt: span.source_text(text).lines().next().unwrap_or_default().trim().chars().take(120).collect(),
            }
        };
        for deletion in &operations {
            let Some(span) = pruning_site(deletion) else { continue };
            let mut sites = vec![site(span, "Pruning the reconstructed child")];
            let mask = cx.deletion(deletion).and_then(|(shape, builder, mask)| {
                cx.builder(&parsed.program.body, builder, &shape)?;
                let peers = || operations.iter().filter(|op| op.wrapper == deletion.wrapper);
                let (payload, insert) = peers().find_map(|op| cx.insertion(op, &shape, builder))?;
                let lookup = peers().find_map(|op| cx.lookup(op, &shape, payload))?;
                sites.push(site(insert, "Insertion stores the terminal value"));
                sites.push(site(lookup, "Lookup reads the same terminal value"));
                Some(mask)
            });
            result.push(Pruning {
                name: deletion.name.into(),
                digest: format!("{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes())),
                sites,
                mask,
            });
        }
    }
    result
}

fn pruning_site(op: &Operation<'_>) -> Option<Span> {
    if op.params.len() != 2 || !op.body.iter().any(|s| matches!(s, Statement::WhileStatement(_))) {
        return None;
    }
    op.body.iter().find_map(|s| {
        let Statement::ForStatement(f) = s else { return None };
        block(&f.body).iter().find_map(|s| {
            let (_, Expression::ConditionalExpression(test)) = variable(s)? else { return None };
            Some(test.test.span())
        })
    })
}

fn block<'a>(s: &'a Statement<'a>) -> Block<'a> {
    match s {
        Statement::BlockStatement(b) => &b.body,
        _ => std::slice::from_ref(s),
    }
}

fn branch<'a>(s: &'a Statement<'a>) -> Option<(Expr<'a>, Block<'a>, Block<'a>)> {
    let Statement::IfStatement(b) = s else { return None };
    Some((&b.test, block(&b.consequent), b.alternate.as_ref().map_or(&[], block)))
}

fn declaration<'a>(decl: &'a VariableDeclaration<'a>) -> Option<(SymbolId, Expr<'a>)> {
    let [item] = &decl.declarations[..] else { return None };
    Some((item.id.get_binding_identifier()?.symbol_id.get()?, item.init.as_ref()?.get_inner_expression()))
}

fn variable<'a>(s: &'a Statement<'a>) -> Option<(SymbolId, Expr<'a>)> {
    let Statement::VariableDeclaration(v) = s else { return None };
    declaration(v)
}

fn returned<'a>(body: Block<'a>) -> Option<Expr<'a>> {
    let [Statement::ReturnStatement(r)] = body else { return None };
    Some(r.argument.as_ref()?.get_inner_expression())
}

fn expression<'a>(s: &'a Statement<'a>) -> Option<Expr<'a>> {
    let Statement::ExpressionStatement(e) = s else { return None };
    Some(e.expression.get_inner_expression())
}

fn assignment<'a>(s: &'a Statement<'a>) -> Option<&'a AssignmentExpression<'a>> {
    let Expression::AssignmentExpression(a) = expression(s)? else { return None };
    (a.operator == AssignmentOperator::Assign).then_some(a)
}

fn binary<'a>(e: Expr<'a>, operator: BinaryOperator) -> Option<(Expr<'a>, Expr<'a>)> {
    let Expression::BinaryExpression(b) = e.get_inner_expression() else { return None };
    (b.operator == operator).then_some((b.left.get_inner_expression(), b.right.get_inner_expression()))
}

fn fields<'a>(e: Expr<'a>) -> Option<Fields<'a>> {
    let Expression::ObjectExpression(obj) = e.get_inner_expression() else { return None };
    let mut fields = BTreeMap::new();
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { return None };
        let oxc_ast::ast::PropertyKey::StaticIdentifier(key) = &p.key else { return None };
        if fields.insert(key.name.as_str(), p.value.get_inner_expression()).is_some() {
            return None;
        }
    }
    Some(fields)
}

fn number(e: Expr<'_>, n: i8) -> bool {
    if n < 0 {
        matches!(e, Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation && u.argument.is_number_value(-f64::from(n)))
    } else {
        e.is_number_value(f64::from(n))
    }
}

impl Context<'_> {
    fn reference(&self, id: &IdentifierReference<'_>) -> Option<SymbolId> {
        self.scope.get_reference(id.reference_id.get()?).symbol_id()
    }

    fn symbol(&self, e: Expr<'_>) -> Option<SymbolId> {
        let Expression::Identifier(id) = e.get_inner_expression() else { return None };
        self.reference(id)
    }

    fn undefined(&self, e: Expr<'_>) -> bool {
        matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == "undefined" && self.reference(id).is_none())
    }

    fn field<'a>(&self, e: Expr<'a>, object: SymbolId) -> Option<&'a str> {
        let Expression::StaticMemberExpression(m) = e.get_inner_expression() else { return None };
        (!m.optional && self.symbol(&m.object)? == object).then_some(m.property.name.as_str())
    }

    fn index<'a>(&self, e: Expr<'a>, array: SymbolId) -> Option<Expr<'a>> {
        let Expression::ComputedMemberExpression(m) = e.get_inner_expression() else { return None };
        (!m.optional && self.symbol(&m.object)? == array).then_some(m.expression.get_inner_expression())
    }

    fn length_minus(&self, e: Expr<'_>, array: SymbolId, offset: i8) -> Option<()> {
        let (length, count) = binary(e, BinaryOperator::Subtraction)?;
        (self.field(length, array)? == "length" && number(count, offset)).then_some(())
    }

    fn push<'a>(&self, s: &'a Statement<'a>, stack: SymbolId) -> Option<Expr<'a>> {
        let Expression::CallExpression(call) = expression(s)? else { return None };
        let [arg] = &call.arguments[..] else { return None };
        (self.field(&call.callee, stack)? == "push" && !call.optional).then_some(arg.as_expression()?)
    }

    fn step(&self, s: &Statement<'_>, cursor: SymbolId, op: UpdateOperator) -> Option<()> {
        match expression(s)? {
            Expression::UpdateExpression(u) => self.update(u, cursor, op),
            Expression::AssignmentExpression(a) => {
                let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else { return None };
                let expected = if op == UpdateOperator::Increment { AssignmentOperator::Addition } else { AssignmentOperator::Subtraction };
                (self.reference(id)? == cursor && a.operator == expected && number(&a.right, 1)).then_some(())
            }
            _ => None,
        }
    }

    fn update(&self, u: &oxc_ast::ast::UpdateExpression<'_>, cursor: SymbolId, op: UpdateOperator) -> Option<()> {
        let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument else { return None };
        (u.operator == op && self.reference(id)? == cursor).then_some(())
    }

    fn operation<'a>(&self, stmt: &'a Statement<'a>) -> Option<Operation<'a>> {
        let Statement::ExportDeclaration(export) = stmt else { return None };
        let (name, params, body, wrapper): (_, &FormalParameters, _, _) = match &export.declaration {
            Declaration::FunctionDeclaration(f) if !f.r#async && !f.generator => {
                (f.id.as_ref()?.name.as_str(), &f.params, f.body.as_ref()?.as_ref(), None)
            }
            Declaration::VariableDeclaration(v) => {
                let (_, init) = declaration(v)?;
                let (func, wrapper) = if let Expression::CallExpression(call) = init {
                    let [arity, func] = &call.arguments[..] else { return None };
                    let Expression::ArrowFunctionExpression(f) = func.as_expression()? else { return None };
                    if !arity.as_expression()?.is_number_value(f.params.items.len() as f64) {
                        return None;
                    }
                    let wrapper = self.symbol(&call.callee)?;
                    if !self.scope.symbol_flags(wrapper).is_import() {
                        return None;
                    }
                    (f, Some(wrapper))
                } else {
                    let Expression::ArrowFunctionExpression(f) = init else { return None };
                    (f, None)
                };
                let ArrowFunctionBody::FunctionBody(body) = &func.body else { return None };
                if func.r#async {
                    return None;
                }
                (v.declarations[0].id.get_binding_identifier()?.name.as_str(), &func.params, body.as_ref(), wrapper)
            }
            _ => return None,
        };
        let params = params.items.iter().map(|p| p.pattern.get_binding_identifier()?.symbol_id.get()).collect::<Option<Vec<_>>>()?;
        Some(Operation { name, params, body: &body.statements, wrapper })
    }

    fn walk<'a>(&self, op: &Operation<'a>, node: SymbolId, insert_path: Option<Path>) -> Option<Walk<'a>> {
        let [tree, key, ..] = op.params[..] else { return None };
        let (cursor, w) = op.body.windows(2).find_map(|pair| match pair {
            [cursor, Statement::WhileStatement(w)] => Some((cursor, w)),
            _ => None,
        })?;
        let (cursor, start) = variable(cursor)?;
        let (i, end) = binary(&w.test, BinaryOperator::LessThan)?;
        if !start.is_number_0() || self.symbol(i)? != cursor || self.field(end, key)? != "length" {
            return None;
        }
        let (first, compare) = match (block(&w.body), insert_path) {
            ([first, push, compare], Some(path)) if self.symbol(self.push(push, path.nodes)?)? == node => (first, compare),
            ([first, compare], None) => (first, compare),
            _ => return None,
        };
        let (character, read) = variable(first)?;
        if self.symbol(self.index(read, key)?)? != cursor {
            return None;
        }
        let (test, first, [second]) = branch(compare)? else { return None };
        let (other, second, equal) = branch(second)?;
        let (left, right, gt, lt) =
            if binary(test, BinaryOperator::GreaterThan).is_some() { (second, first, test, other) } else { (first, second, other, test) };
        let (c, field) = binary(gt, BinaryOperator::GreaterThan)?;
        let letter = self.field(field, node)?;
        let (other_c, other_field) = binary(lt, BinaryOperator::LessThan)?;
        if self.symbol(c)? != character || self.symbol(other_c)? != character || self.field(other_field, node)? != letter {
            return None;
        }
        let last = match (equal, insert_path) {
            ([last, advance], Some(_)) => {
                self.step(advance, cursor, UpdateOperator::Increment)?;
                last
            }
            ([last], None) => last,
            _ => return None,
        };
        let (test, terminal, middle) = branch(last)?;
        let (pos, last) = binary(test, BinaryOperator::StrictEquality)?;
        if self.symbol(pos)? != cursor {
            return None;
        }
        self.length_minus(last, key, 1)?;
        Some(Walk { tree, key, node, cursor, letter, character, branches: [left, middle, right], terminal, span: test.span() })
    }

    fn absent_field<'a>(&self, test: Expr<'a>, node: SymbolId, op: BinaryOperator) -> Option<&'a str> {
        let (a, b) = binary(test, op)?;
        if self.undefined(b) {
            self.field(a, node)
        } else if self.undefined(a) {
            self.field(b, node)
        } else {
            None
        }
    }

    fn assign_node<'a>(&self, s: &'a Statement<'a>, node: SymbolId) -> Option<Expr<'a>> {
        let a = assignment(s)?;
        let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else { return None };
        (self.reference(id)? == node).then_some(a.right.get_inner_expression())
    }

    fn record(&self, pair: Block<'_>, path: Path, node: SymbolId, direction: i8) -> Option<()> {
        let [push_node, push_dir] = pair else { return None };
        (self.symbol(self.push(push_node, path.nodes)?)? == node && number(self.push(push_dir, path.directions)?, direction)).then_some(())
    }

    fn descend<'a>(&self, walk: &Walk<'a>, path: Option<Path>, mut miss: impl FnMut(Expr<'a>) -> Option<()>) -> Option<[&'a str; 3]> {
        let mut edges = [""; 3];
        for (index, edge) in edges.iter_mut().enumerate() {
            let [check] = walk.branches[index] else { return None };
            let (test, missing, found) = branch(check)?;
            *edge = self.absent_field(test, walk.node, BinaryOperator::StrictEquality)?;
            miss(returned(missing)?)?;
            let steps = if index == 1 {
                let (advance, steps) = found.split_last()?;
                self.step(advance, walk.cursor, UpdateOperator::Increment)?;
                steps
            } else {
                found
            };
            let (move_node, trace) = steps.split_last()?;
            if self.field(self.assign_node(move_node, walk.node)?, walk.node)? != *edge {
                return None;
            }
            if let Some(path) = path {
                self.record(trace, path, walk.node, index as i8 - 1)?;
            } else if !trace.is_empty() {
                return None;
            }
        }
        Some(edges)
    }

    fn guard<'a>(&self, s: &'a Statement<'a>, node: Option<SymbolId>, key: SymbolId) -> Option<Expr<'a>> {
        let (test, early, []) = branch(s)? else { return None };
        let empty = if let Some(node) = node {
            let Expression::LogicalExpression(or) = test else { return None };
            let (n, absent) = binary(&or.left, BinaryOperator::StrictEquality)?;
            if or.operator != LogicalOperator::Or || self.symbol(n)? != node || !self.undefined(absent) {
                return None;
            }
            &or.right
        } else {
            test
        };
        let (length, zero) = binary(empty, BinaryOperator::StrictEquality)?;
        if self.field(length, key)? != "length" || !zero.is_number_0() {
            return None;
        }
        returned(early)
    }

    fn deletion<'a>(&self, op: &Operation<'a>) -> Option<(Shape<'a>, SymbolId, u8)> {
        let [
            root,
            guard,
            count,
            directions,
            nodes,
            _,
            Statement::WhileStatement(_),
            removed,
            clear,
            Statement::ForStatement(rebuild),
            tail @ ..,
        ] = op.body
        else {
            return None;
        };
        let (node, start) = variable(root)?;
        let walk = self.walk(op, node, None)?;
        let root = self.field(start, walk.tree)?;
        let path = Path { nodes: stack(nodes)?, directions: stack(directions)? };
        let (size, count_field) = self.size(count, node, BinaryOperator::Subtraction)?;
        let unchanged = |e| (self.symbol(e)? == walk.tree).then_some(());
        unchanged(self.guard(guard, Some(node), walk.key)?)?;
        let edges = self.descend(&walk, Some(path), unchanged)?;
        let [check] = walk.terminal else { return None };
        let (test, present, missing) = branch(check)?;
        let value = self.absent_field(test, node, BinaryOperator::StrictInequality)?;
        unchanged(returned(missing)?)?;
        let (advance, record) = present.split_last()?;
        self.record(record, path, node, 0)?;
        self.step(advance, walk.cursor, UpdateOperator::Increment)?;

        let shape = Shape { root, letter: walk.letter, count: count_field, value, edges };
        let slots = [walk.letter, count_field, value, edges[0], edges[1], edges[2]];
        if slots.iter().enumerate().any(|(i, slot)| slots[..i].contains(slot)) {
            return None;
        }
        let (leaf, read) = variable(removed)?;
        self.length_minus(self.index(read, path.nodes)?, path.nodes, 1)?;
        let (pos, copy) = self.write(path.nodes, clear)?;
        self.length_minus(pos, path.nodes, 1)?;
        self.copy_node(&shape, leaf, &copy, size, value)?;
        if copy.contains_key(value) {
            return None;
        }
        let Rebuild::Prune(mask) = self.rebuild(rebuild, path, &shape, size)? else { return None };
        let builder = self.finish(tail, path.nodes, count_field, size)?;
        Some((shape, builder, mask))
    }

    fn size<'a>(&self, count: &'a Statement<'a>, node: SymbolId, op: BinaryOperator) -> Option<(SymbolId, &'a str)> {
        let (size, init) = variable(count)?;
        let (field, one) = binary(init, op)?;
        number(one, 1).then_some((size, self.field(field, node)?))
    }

    fn write<'a>(&self, stack: SymbolId, stmt: &'a Statement<'a>) -> Option<(Expr<'a>, Fields<'a>)> {
        let a = assignment(stmt)?;
        let AssignmentTarget::ComputedMemberExpression(m) = &a.left else { return None };
        (self.symbol(&m.object)? == stack).then_some((&m.expression, fields(&a.right)?))
    }

    fn copy_node(&self, shape: &Shape<'_>, src: SymbolId, copy: &Fields<'_>, size: SymbolId, replaced: &str) -> Option<()> {
        if self.symbol(copy.get(shape.count)?)? != size {
            return None;
        }
        for field in [shape.letter, shape.value].into_iter().chain(shape.edges) {
            if field != replaced && self.field(copy.get(field)?, src)? != field {
                return None;
            }
        }
        (copy.len() == 5 + usize::from(copy.contains_key(replaced))).then_some(())
    }

    fn finish(&self, tail: Block<'_>, nodes: SymbolId, count: &str, size: SymbolId) -> Option<SymbolId> {
        let [set, rest @ ..] = tail else { return None };
        let a = assignment(set)?;
        let AssignmentTarget::StaticMemberExpression(m) = &a.left else { return None };
        if !self.index(&m.object, nodes)?.is_number_0() || m.property.name != count || self.symbol(&a.right)? != size {
            return None;
        }
        let Expression::CallExpression(call) = returned(rest)? else { return None };
        let [first] = &call.arguments[..] else { return None };
        if !self.index(first.as_expression()?, nodes)?.is_number_0() {
            return None;
        }
        self.symbol(&call.callee)
    }

    // The returned tree must expose the rebuilt root under the field that all three operations read.
    fn builder(&self, body: Block<'_>, builder: SymbolId, shape: &Shape<'_>) -> Option<()> {
        let init = body.iter().find_map(|s| {
            let (id, init) = variable(s)?;
            (id == builder).then_some(init)
        })?;
        let Expression::ArrowFunctionExpression(f) = init else { return None };
        let [param] = &f.params.items[..] else { return None };
        let root = param.pattern.get_binding_identifier()?.symbol_id.get()?;
        if f.r#async || !self.scope.symbol_flags(builder).is_const_variable() {
            return None;
        }
        let ArrowFunctionBody::FunctionBody(block) = &f.body else {
            let obj = fields(f.body.as_expression()?)?;
            return (obj.len() == 1 && self.symbol(obj.get(shape.root)?)? == root).then_some(());
        };
        let [create, set, count, tail @ ..] = &block.statements[..] else { return None };
        let (tree, Expression::CallExpression(call)) = variable(create)? else { return None };
        let Expression::StaticMemberExpression(factory) = &call.callee else { return None };
        if call.arguments.len() != 1 || !call.callee.is_specific_member_access("Object", "create") || self.symbol(&factory.object).is_some()
        {
            return None;
        }
        let set = assignment(set)?;
        let AssignmentTarget::StaticMemberExpression(link) = &set.left else { return None };
        if self.symbol(&link.object)? != tree || link.property.name != shape.root || self.symbol(&set.right)? != root {
            return None;
        }
        let count = assignment(count)?;
        let AssignmentTarget::StaticMemberExpression(size) = &count.left else { return None };
        let Expression::LogicalExpression(fallback) = &count.right else { return None };
        let Expression::ChainExpression(chain) = &fallback.left else { return None };
        let ChainElement::StaticMemberExpression(read) = &chain.expression else { return None };
        (self.symbol(&size.object)? == tree
            && size.property.name != shape.root
            && fallback.operator == LogicalOperator::Coalesce
            && fallback.right.is_number_0()
            && self.symbol(&read.object)? == root
            && read.property.name == shape.count
            && self.symbol(returned(tail)?)? == tree)
            .then_some(())
    }

    fn mask(&self, test: Expr<'_>, child: SymbolId, shape: &Shape<'_>) -> Option<u8> {
        if let Expression::LogicalExpression(and) = test.get_inner_expression() {
            if and.operator != LogicalOperator::And {
                return None;
            }
            return Some(self.mask(&and.left, child, shape)? | self.mask(&and.right, child, shape)?);
        }
        let field = self.absent_field(test, child, BinaryOperator::StrictEquality)?;
        let bit = [shape.value].into_iter().chain(shape.edges).position(|slot| slot == field)?;
        Some(8 >> bit)
    }

    fn next_child(&self, e: Expr<'_>, path: Path, index: SymbolId) -> Option<()> {
        let (s, one) = binary(self.index(e, path.nodes)?, BinaryOperator::Addition)?;
        (self.symbol(s)? == index && number(one, 1)).then_some(())
    }

    fn rebuild(&self, f: &ForStatement<'_>, path: Path, shape: &Shape<'_>, size: SymbolId) -> Option<Rebuild> {
        let ForStatementInit::VariableDeclaration(init) = f.init.as_ref()? else { return None };
        let (index, start) = declaration(init)?;
        self.length_minus(start, path.nodes, 2)?;
        let (s, zero) = binary(f.test.as_ref()?, BinaryOperator::GreaterEqualThan)?;
        if self.symbol(s)? != index || !zero.is_number_0() {
            return None;
        }
        let Expression::UpdateExpression(update) = f.update.as_ref()? else { return None };
        self.update(update, index, UpdateOperator::Decrement)?;

        let [parent, direction, rest @ ..] = block(&f.body) else { return None };
        let (parent, source) = variable(parent)?;
        let (direction, tag) = variable(direction)?;
        if self.symbol(self.index(source, path.nodes)?)? != index || self.symbol(self.index(tag, path.directions)?)? != index {
            return None;
        }
        let (replacement, mode, dispatch) = match rest {
            [dispatch] => (None, Rebuild::Keep, dispatch),
            [child, select, dispatch] => {
                let (child, read) = variable(child)?;
                self.next_child(read, path, index)?;
                let (selected, Expression::ConditionalExpression(choice)) = variable(select)? else { return None };
                if !self.undefined(&choice.consequent) || self.symbol(&choice.alternate)? != child {
                    return None;
                }
                (Some(selected), Rebuild::Prune(self.mask(&choice.test, child, shape)?), dispatch)
            }
            _ => return None,
        };
        let (negative, left, [other]) = branch(dispatch)? else { return None };
        let (positive, right, middle) = branch(other)?;
        for (test, value) in [(negative, -1), (positive, 1)] {
            let (d, tag) = binary(test, BinaryOperator::StrictEquality)?;
            if self.symbol(d)? != direction || !number(tag, value) {
                return None;
            }
        }
        for (edge, body) in shape.edges.into_iter().zip([left, middle, right]) {
            let [write] = body else { return None };
            let (pos, copy) = self.write(path.nodes, write)?;
            if self.symbol(pos)? != index {
                return None;
            }
            self.copy_node(shape, parent, &copy, size, edge)?;
            let child = *copy.get(edge)?;
            if let Some(selected) = replacement {
                if self.symbol(child)? != selected {
                    return None;
                }
            } else {
                self.next_child(child, path, index)?;
            }
        }
        Some(mode)
    }

    fn insert_edges<'a>(&self, walk: &Walk<'a>, shape: &Shape<'_>, path: Path, size: SymbolId) -> Option<()> {
        let node = walk.node;
        for (i, edge) in shape.edges.iter().enumerate() {
            let direction = i as i8 - 1;
            let (test, create, reuse) = match walk.branches[i] {
                [push, check] if i != 1 && number(self.push(push, path.directions)?, direction) => branch(check)?,
                [check] if i == 1 => branch(check)?,
                _ => return None,
            };
            if self.absent_field(test, node, BinaryOperator::StrictEquality)? != *edge {
                return None;
            }
            let move_node = |steps: Block<'a>| {
                let step = match steps {
                    [push, step] if i == 1 && number(self.push(push, path.directions)?, 0) => step,
                    [step] if i != 1 => step,
                    _ => return None,
                };
                self.assign_node(step, node)
            };
            if self.field(move_node(reuse)?, node)? != *edge {
                return None;
            }
            let fresh = fields(move_node(create)?)?;
            if fresh.len() != 2 || self.symbol(fresh.get(shape.count)?)? != size {
                return None;
            }
            let ch = fresh.get(shape.letter)?;
            if i == 1 {
                let (pos, one) = binary(self.index(ch, walk.key)?, BinaryOperator::Addition)?;
                if self.symbol(pos)? != walk.cursor || !number(one, 1) {
                    return None;
                }
            } else if self.symbol(ch)? != walk.character {
                return None;
            }
        }

        Some(())
    }

    fn insertion<'a>(&self, op: &Operation<'a>, shape: &Shape<'_>, builder: SymbolId) -> Option<(&'a str, Span)> {
        let [_, _, value] = op.params[..] else { return None };
        let [guard, directions, nodes, root, count, _, Statement::WhileStatement(_), Statement::ForStatement(rebuild), tail @ ..] = op.body
        else {
            return None;
        };
        let path = Path { nodes: stack(nodes)?, directions: stack(directions)? };
        let (node, Expression::LogicalExpression(init)) = variable(root)? else { return None };
        let walk = self.walk(op, node, Some(path))?;
        if self.symbol(self.guard(guard, None, walk.key)?)? != walk.tree
            || walk.letter != shape.letter
            || init.operator != LogicalOperator::Coalesce
            || self.field(&init.left, walk.tree)? != shape.root
        {
            return None;
        }
        let (size, count_field) = self.size(count, node, BinaryOperator::Addition)?;
        let new = fields(&init.right)?;
        if count_field != shape.count
            || new.len() != 2
            || !new.get(count_field)?.is_number_0()
            || !self.index(new.get(shape.letter)?, walk.key)?.is_number_0()
        {
            return None;
        }
        self.insert_edges(&walk, shape, path, size)?;

        let [check, write] = walk.terminal else { return None };
        let (present, [decrement], []) = branch(check)? else { return None };
        if self.absent_field(present, node, BinaryOperator::StrictInequality)? != shape.value {
            return None;
        }
        self.step(decrement, size, UpdateOperator::Decrement)?;
        let (pos, leaf) = self.write(path.nodes, write)?;
        self.length_minus(pos, path.nodes, 1)?;
        self.copy_node(shape, node, &leaf, size, shape.value)?;
        let payload = fields(leaf.get(shape.value)?)?;
        let (&slot, expr) = payload.first_key_value()?;
        if payload.len() != 1 || self.symbol(expr)? != value {
            return None;
        }
        let Rebuild::Keep = self.rebuild(rebuild, path, shape, size)? else { return None };
        if self.finish(tail, path.nodes, count_field, size)? != builder {
            return None;
        }
        Some((slot, write.span()))
    }

    fn lookup(&self, op: &Operation<'_>, shape: &Shape<'_>, payload: &str) -> Option<Span> {
        if op.params.len() != 2 {
            return None;
        }
        let [root, guard, _, Statement::WhileStatement(_), tail @ ..] = op.body else { return None };
        let (node, start) = variable(root)?;
        let walk = self.walk(op, node, None)?;
        if self.field(start, walk.tree)? != shape.root || walk.letter != shape.letter {
            return None;
        }
        let Expression::CallExpression(none) = self.guard(guard, Some(node), walk.key)? else { return None };
        let Expression::StaticMemberExpression(method) = &none.callee else { return None };
        let container = self.symbol(&method.object)?;
        if !self.scope.symbol_flags(container).is_import() {
            return None;
        }
        let missing = |e: Expr<'_>| {
            let Expression::CallExpression(call) = e else { return None };
            (call.arguments.is_empty() && self.field(&call.callee, container)? == method.property.name.as_str()).then_some(())
        };
        if !none.arguments.is_empty() || self.descend(&walk, None, missing)? != shape.edges {
            return None;
        }
        missing(returned(tail)?)?;
        let Expression::ConditionalExpression(read) = returned(walk.terminal)? else { return None };
        if self.absent_field(&read.test, node, BinaryOperator::StrictEquality)? != shape.value {
            return None;
        }
        missing(&read.consequent)?;
        let Expression::CallExpression(some) = &read.alternate else { return None };
        let [arg] = &some.arguments[..] else { return None };
        let Expression::StaticMemberExpression(unwrapped) = arg.as_expression()? else { return None };
        if self.field(&some.callee, container)? == method.property.name.as_str()
            || self.field(&unwrapped.object, node)? != shape.value
            || unwrapped.property.name != payload
        {
            return None;
        }
        Some(walk.span)
    }
}

fn stack(s: &Statement<'_>) -> Option<SymbolId> {
    let (id, Expression::ArrayExpression(array)) = variable(s)? else { return None };
    array.elements.is_empty().then_some(id)
}
