//! Join a CRLF scanner to the edit and the reader of the same document cache.

use super::generated_encoder::{detect_hazard, unwrap_ts};
use super::local::LineIndex;
use crate::model::{FileKind, Program};
use crate::study::StudySite;
use BinaryOperator::*;
use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{ContentEq, GetSpan, SourceType, Span};
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Invalidation {
    None,
    LeftOrRightJoin,
    LeftAndRightJoin,
    LeftOnly,
    RightOnly,
}

pub(crate) struct Document {
    pub id: String,
    pub digest: String,
    pub sites: Vec<StudySite>,
    pub policy: Result<Invalidation, &'static str>,
}

fn block<'a>(s: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match s {
        Statement::BlockStatement(b) => &b.body,
        _ => std::slice::from_ref(s),
    }
}

fn expr<'a>(s: &'a Statement<'a>) -> Option<&'a Expression<'a>> {
    let Statement::ExpressionStatement(s) = s else { return None };
    Some(unwrap_ts(&s.expression))
}

fn returned<'a>(s: &'a Statement<'a>) -> Option<&'a Expression<'a>> {
    let [Statement::ReturnStatement(r)] = block(s) else { return None };
    Some(unwrap_ts(r.argument.as_ref()?))
}

fn named(e: &Expression<'_>, name: &str) -> bool {
    unwrap_ts(e).is_specific_id(name)
}

fn variable<'a>(s: &'a Statement<'a>) -> Option<(&'a str, &'a Expression<'a>)> {
    let Statement::VariableDeclaration(v) = s else { return None };
    let [d] = v.declarations.as_slice() else { return None };
    Some((d.id.get_identifier_name()?.as_str(), unwrap_ts(d.init.as_ref()?)))
}

fn param<'a>(f: &'a Function<'a>, index: usize) -> Option<&'a str> {
    Some(f.params.items.get(index)?.pattern.get_identifier_name()?.as_str())
}

fn statements<'a>(f: &'a Function<'a>) -> Option<&'a [Statement<'a>]> {
    if f.r#async || f.generator {
        return None;
    }
    Some(&f.body.as_ref()?.statements)
}

fn member<'a>(e: &'a Expression<'a>, key: &str) -> Option<&'a Expression<'a>> {
    let Expression::StaticMemberExpression(m) = unwrap_ts(e) else { return None };
    (m.property.name == key && !m.optional).then_some(unwrap_ts(&m.object))
}

fn field(e: &Expression<'_>, name: &str) -> bool {
    matches!(member(e, name), Some(Expression::ThisExpression(_)))
}

fn write<'a>(s: &'a Statement<'a>) -> Option<(&'a str, &'a Expression<'a>)> {
    let Expression::AssignmentExpression(a) = expr(s)? else { return None };
    let AssignmentTarget::StaticMemberExpression(m) = &a.left else { return None };
    (a.operator == AssignmentOperator::Assign && matches!(m.object, Expression::ThisExpression(_)))
        .then_some((m.property.name.as_str(), unwrap_ts(&a.right)))
}

fn call<'a>(e: &'a Expression<'a>, arity: usize) -> Option<&'a CallExpression<'a>> {
    let Expression::CallExpression(c) = unwrap_ts(e) else { return None };
    (!c.optional && c.arguments.len() == arity).then_some(c)
}

fn method<'a>(e: &'a Expression<'a>, arity: usize) -> Option<(&'a str, &'a CallExpression<'a>)> {
    let c = call(e, arity)?;
    let Expression::StaticMemberExpression(m) = &c.callee else { return None };
    matches!(m.object, Expression::ThisExpression(_)).then_some((m.property.name.as_str(), c))
}

fn arg<'a>(c: &'a CallExpression<'a>, index: usize) -> Option<&'a Expression<'a>> {
    Some(unwrap_ts(c.arguments.get(index)?.as_expression()?))
}

fn binary<'a>(e: &'a Expression<'a>, op: BinaryOperator) -> Option<(&'a Expression<'a>, &'a Expression<'a>)> {
    let Expression::BinaryExpression(b) = unwrap_ts(e) else { return None };
    (b.operator == op).then_some((unwrap_ts(&b.left), unwrap_ts(&b.right)))
}

fn plus_one<'a>(e: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    let (a, b) = binary(e, Addition)?;
    b.is_number_value(1.).then_some(a)
}

fn length(e: &Expression<'_>, name: &str) -> bool {
    member(e, "length").is_some_and(|obj| named(obj, name))
}

fn step(e: &Expression<'_>, name: &str, op: UpdateOperator) -> bool {
    matches!(unwrap_ts(e), Expression::UpdateExpression(u) if u.operator == op &&
        matches!(&u.argument, SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if id.name == name))
}

fn loop_bounds<'a>(s: &'a Statement<'a>) -> Option<(&'a str, &'a Expression<'a>, &'a Expression<'a>, &'a [Statement<'a>])> {
    let Statement::ForStatement(f) = s else { return None };
    let ForStatementInit::VariableDeclaration(init) = f.init.as_ref()? else { return None };
    let (index, rest) = init.declarations.split_first()?;
    let name = index.id.get_identifier_name()?.as_str();
    let (lhs, rhs) = binary(f.test.as_ref()?, LessThan)?;
    if !named(lhs, name) || !step(f.update.as_ref()?, name, UpdateOperator::Increment) {
        return None;
    }
    let bound = match rest {
        [] => rhs,
        [n] if named(rhs, n.id.get_identifier_name()?.as_str()) => n.init.as_ref()?,
        _ => return None,
    };
    Some((name, index.init.as_ref()?, bound, block(&f.body)))
}

struct File<'a> {
    sem: &'a Semantic<'a>,
    path: &'a str,
    text: &'a str,
    lines: LineIndex<'a>,
    hazard: bool,
}

impl<'a> File<'a> {
    fn site(&self, span: Span, label: &str) -> StudySite {
        let loc = self.lines.span(span.start, span.end);
        StudySite {
            path: self.path.into(),
            line: loc.line,
            column: loc.column,
            label: label.into(),
            excerpt: span.source_text(self.text).lines().next().unwrap_or_default().trim().into(),
        }
    }

    fn symbol(&self, e: &Expression<'_>) -> Option<SymbolId> {
        let id = unwrap_ts(e).get_identifier_reference()?;
        let scope = self.sem.scoping();
        let symbol = scope.get_reference(id.reference_id.get()?).symbol_id()?;
        (!scope.get_resolved_references(symbol).any(|r| r.is_write())).then_some(symbol)
    }

    fn declaration(&self, e: &Expression<'_>) -> Option<AstKind<'a>> {
        Some(self.sem.nodes().kind(self.sem.scoping().symbol_declaration(self.symbol(e)?)))
    }

    fn code(&self, e: &Expression<'_>, value: u8) -> bool {
        if e.is_number_value(value.into()) {
            return true;
        }
        let Expression::StaticMemberExpression(m) = e else { return false };
        let Some(AstKind::TSEnumDeclaration(d)) = self.declaration(&m.object) else { return false };
        d.body.members.iter().any(|entry| {
            matches!(&entry.id, TSEnumMemberName::Identifier(id) if id.name == m.property.name)
                && entry.initializer.as_ref().is_some_and(|v| v.is_number_value(value.into()))
        })
    }

    fn eol(&self, e: &Expression<'_>, ch: &str) -> Option<()> {
        let (test, ch) = if let Some(c) = call(e, 1) {
            let AstKind::Function(f) = self.declaration(&c.callee)? else { return None };
            let [ret] = statements(f)? else { return None };
            if !named(arg(c, 0)?, ch) {
                return None;
            }
            (returned(ret)?, param(f, 0)?)
        } else {
            (e, ch)
        };
        let Expression::LogicalExpression(l) = test else { return None };
        let (a, b) = binary(&l.left, StrictEquality)?;
        let (c, d) = binary(&l.right, StrictEquality)?;
        (l.operator == LogicalOperator::Or
            && named(a, ch)
            && named(c, ch)
            && (self.code(b, 13) && self.code(d, 10) || self.code(b, 10) && self.code(d, 13)))
        .then_some(())
    }

    fn scanner(&self, f: &Function<'_>) -> Option<()> {
        let (text, initial, offset) = (param(f, 0)?, param(f, 1)?, param(f, 2)?);
        if !f.params.items[2].initializer.as_ref()?.is_number_0() {
            return None;
        }
        let [init, scan, ret] = statements(f)? else { return None };
        let (out, Expression::ConditionalExpression(seed)) = variable(init)? else { return None };
        let (Expression::ArrayExpression(yes), Expression::ArrayExpression(no)) = (&seed.consequent, &seed.alternate) else { return None };
        let [ArrayExpressionElement::Identifier(first)] = yes.elements.as_slice() else { return None };
        if !named(&seed.test, initial) || first.name != offset || !no.elements.is_empty() || !named(returned(ret)?, out) {
            return None;
        }
        let (i, start, end, body) = loop_bounds(scan)?;
        let [read, Statement::IfStatement(check)] = body else { return None };
        let (ch, get) = variable(read)?;
        let read = call(get, 1)?;
        if !start.is_number_0()
            || !length(end, text)
            || !named(member(&read.callee, "charCodeAt")?, text)
            || !named(arg(read, 0)?, i)
            || check.alternate.is_some()
        {
            return None;
        }
        self.eol(unwrap_ts(&check.test), ch)?;
        let [Statement::IfStatement(pair), push] = block(&check.consequent) else { return None };
        let Expression::LogicalExpression(and) = unwrap_ts(&pair.test) else { return None };
        let test = match unwrap_ts(&and.left) {
            Expression::LogicalExpression(guard) if guard.operator == LogicalOperator::And => {
                let (next, len) = binary(&guard.right, LessThan)?;
                if !named(plus_one(next)?, i) || !length(len, text) {
                    return None;
                }
                &guard.left
            }
            e => e,
        };
        let (current, cr) = binary(test, StrictEquality)?;
        let (next, lf) = binary(&and.right, StrictEquality)?;
        let next = call(next, 1)?;
        let [inc] = block(&pair.consequent) else { return None };
        let push = call(expr(push)?, 1)?;
        let (base, index) = binary(plus_one(arg(push, 0)?)?, Addition)?;
        (and.operator == LogicalOperator::And
            && named(current, ch)
            && self.code(cr, 13)
            && self.code(lf, 10)
            && named(member(&next.callee, "charCodeAt")?, text)
            && named(plus_one(arg(next, 0)?)?, i)
            && pair.alternate.is_none()
            && step(expr(inc)?, i, UpdateOperator::Increment)
            && named(member(&push.callee, "push")?, out)
            && named(base, offset)
            && named(index, i))
        .then_some(())
    }
}

struct Edit<'a> {
    text: &'a str,
    start: &'a str,
    end: &'a str,
    insert: &'a Expression<'a>,
}

fn slice<'a>(e: &'a Expression<'a>, text: &str) -> Option<&'a CallExpression<'a>> {
    let Expression::CallExpression(c) = unwrap_ts(e) else { return None };
    let obj = member(&c.callee, "substring").or_else(|| member(&c.callee, "slice"))?;
    (!c.optional && field(obj, text)).then_some(c)
}

fn replacement<'a>(s: &'a Statement<'a>) -> Option<Edit<'a>> {
    let (text, value) = write(s)?;
    let (prefix, suffix) = binary(value, Addition)?;
    let (before, insert) = binary(prefix, Addition)?;
    let before = slice(before, text)?;
    let after = slice(suffix, text)?;
    if before.arguments.len() != 2
        || !arg(before, 0)?.is_number_0()
        || !(after.arguments.len() == 1 || after.arguments.len() == 2 && field(member(arg(after, 1)?, "length")?, text))
    {
        return None;
    }
    let start = arg(before, 1)?.get_identifier_reference()?.name.as_str();
    let end = arg(after, 0)?.get_identifier_reference()?.name.as_str();
    (start != end).then_some(Edit { text, start, end, insert })
}

impl Edit<'_> {
    fn insert_length(&self, e: &Expression<'_>) -> bool {
        member(e, "length").is_some_and(|obj| obj.content_eq(self.insert))
    }

    fn join<'a>(&self, file: &File<'_>, e: &'a Expression<'a>, index: &str) -> Option<()> {
        let Expression::LogicalExpression(and) = unwrap_ts(e) else { return None };
        let (prev, cr) = binary(&and.left, StrictEquality)?;
        let (next, lf) = binary(&and.right, StrictEquality)?;
        let at = |e: &'a Expression<'a>, value: &Expression<'_>, code| {
            if let Expression::ComputedMemberExpression(m) = e {
                let expected = if code == 13 { "\r" } else { "\n" };
                return (field(&m.object, self.text) && value.is_specific_string_literal(expected)).then_some(&m.expression);
            }
            let c = call(e, 1)?;
            (field(member(&c.callee, "charCodeAt")?, self.text) && file.code(value, code)).then_some(arg(c, 0)?)
        };
        let (k, one) = binary(at(prev, cr, 13)?, Subtraction)?;
        (and.operator == LogicalOperator::And && named(k, index) && one.is_number_value(1.) && named(at(next, lf, 10)?, index))
            .then_some(())
    }

    fn guard(&self, file: &File<'_>, stmts: &[Statement<'_>], cache: &str, batch: bool) -> Option<Invalidation> {
        if stmts.is_empty() {
            return Some(Invalidation::None);
        }
        let (Statement::IfStatement(check), bindings) = stmts.split_last()? else { return None };
        let [reset, exit] = block(&check.consequent) else { return None };
        let (target, value) = write(reset)?;
        let exits = match exit {
            Statement::ContinueStatement(c) => batch && c.label.is_none(),
            Statement::ReturnStatement(r) => !batch && r.argument.is_none(),
            _ => false,
        };
        if !exits || target != cache || !value.is_undefined() || check.alternate.is_some() {
            return None;
        }
        let mut end = None;
        let mut joins = BTreeMap::new();
        for s in bindings {
            let (name, e) = variable(s)?;
            if let Some((a, len)) = binary(e, Addition) {
                if !named(a, self.start) || !self.insert_length(len) {
                    return None;
                }
                end = Some(name);
            } else {
                let left = self.join(file, e, self.start).is_some();
                if !left {
                    self.join(file, e, end?)?;
                }
                joins.insert(name, left);
            }
        }
        let side = |e: &Expression<'_>| {
            if let Some(id) = unwrap_ts(e).get_identifier_reference() {
                return joins.get(id.name.as_str()).copied();
            }
            if self.join(file, e, self.start).is_some() {
                return Some(true);
            }
            self.join(file, e, end?).map(|_| false)
        };
        let test = unwrap_ts(&check.test);
        if let Some(left) = side(test) {
            return Some(if left { Invalidation::LeftOnly } else { Invalidation::RightOnly });
        }
        let Expression::LogicalExpression(logic) = test else { return None };
        if side(&logic.left)? == side(&logic.right)? {
            return None;
        }
        match logic.operator {
            LogicalOperator::Or => Some(Invalidation::LeftOrRightJoin),
            LogicalOperator::And => Some(Invalidation::LeftAndRightJoin),
            _ => None,
        }
    }

    fn delta(&self, s: &Statement<'_>) -> Option<()> {
        let (_, value) = variable(s)?;
        let (len, removed) = binary(value, Subtraction)?;
        let (end, start) = binary(removed, Subtraction)?;
        (self.insert_length(len) && named(end, self.end) && named(start, self.start)).then_some(())
    }
}

struct Splice<'a> {
    cache: &'a str,
    added: &'a str,
    lo: &'a str,
    hi: &'a str,
}

impl Splice<'_> {
    fn removed(&self, e: &Expression<'_>) -> bool {
        binary(e, Subtraction).is_some_and(|(hi, lo)| named(hi, self.hi) && named(lo, self.lo))
    }

    fn splice(&self, s: &Statement<'_>) -> Option<Span> {
        let c = call(expr(s)?, 3)?;
        let Argument::SpreadElement(spread) = &c.arguments[2] else { return None };
        (named(member(&c.callee, "splice")?, self.cache)
            && named(plus_one(arg(c, 0)?)?, self.lo)
            && self.removed(arg(c, 1)?)
            && named(&spread.argument, self.added))
        .then_some(c.span)
    }

    fn apply(&self, s: &Statement<'_>) -> Option<Span> {
        let Statement::IfStatement(equal) = s else { return self.splice(s) };
        let (removed, len) = binary(&equal.test, StrictEquality)?;
        if !self.removed(removed) || !length(len, self.added) {
            return None;
        }
        let [overwrite] = block(&equal.consequent) else { return None };
        let (i, start, end, body) = loop_bounds(overwrite)?;
        let [set] = body else { return None };
        let Expression::AssignmentExpression(a) = expr(set)? else { return None };
        let AssignmentTarget::ComputedMemberExpression(m) = &a.left else { return None };
        let (index, lo) = binary(plus_one(&m.expression)?, Addition)?;
        let Expression::ComputedMemberExpression(rhs) = unwrap_ts(&a.right) else { return None };
        if !start.is_number_0()
            || !length(end, self.added)
            || !named(&m.object, self.cache)
            || !named(index, i)
            || !named(lo, self.lo)
            || a.operator != AssignmentOperator::Assign
            || !named(&rhs.object, self.added)
            || !named(&rhs.expression, i)
        {
            return None;
        }
        let [other] = block(equal.alternate.as_ref()?) else { return None };
        // At most three new starts are possible in the finite domain.
        if let Statement::IfStatement(small) = other {
            let (len, max) = binary(&small.test, LessThan)?;
            if !length(len, self.added) || !matches!(max, Expression::NumericLiteral(n) if n.value > 3.) {
                return None;
            }
            let [small] = block(&small.consequent) else { return None };
            return self.splice(small);
        }
        self.splice(other)
    }

    fn translate(&self, s: &Statement<'_>, delta: &str) -> Option<()> {
        let s = if let Statement::IfStatement(check) = s {
            let (lhs, rhs) = binary(&check.test, StrictInequality)?;
            if !named(lhs, delta) || !rhs.is_number_0() || check.alternate.is_some() {
                return None;
            }
            let [s] = block(&check.consequent) else { return None };
            s
        } else {
            s
        };
        let (i, start, end, body) = loop_bounds(s)?;
        let (first, len) = binary(start, Addition)?;
        if !named(plus_one(first)?, self.lo) || !length(len, self.added) || !length(end, self.cache) {
            return None;
        }
        let [set] = body else { return None };
        let Expression::AssignmentExpression(a) = expr(set)? else { return None };
        let AssignmentTarget::ComputedMemberExpression(m) = &a.left else { return None };
        if !named(&m.object, self.cache) || !named(&m.expression, i) {
            return None;
        }
        match a.operator {
            AssignmentOperator::Addition => named(&a.right, delta).then_some(()),
            AssignmentOperator::Assign => {
                let (old, d) = binary(&a.right, Addition)?;
                let Expression::ComputedMemberExpression(rhs) = old else { return None };
                (named(&rhs.object, self.cache) && named(&rhs.expression, i) && named(d, delta)).then_some(())
            }
            _ => None,
        }
    }
}

struct Method<'a> {
    name: &'a str,
    function: &'a Function<'a>,
    public: bool,
}

struct Receiver<'a> {
    name: &'a str,
    methods: Vec<Method<'a>>,
    constructor: &'a Function<'a>,
    initial: BTreeMap<&'a str, &'a Expression<'a>>,
}

fn key<'a>(k: &'a PropertyKey<'a>) -> Option<&'a str> {
    let PropertyKey::StaticIdentifier(id) = k else { return None };
    Some(id.name.as_str())
}

fn argument(f: &Function<'_>, name: &str) -> bool {
    f.params.items.iter().any(|p| p.pattern.get_identifier_name().is_some_and(|id| id == name))
}

impl<'a> Receiver<'a> {
    fn class(c: &'a Class<'a>) -> Option<Self> {
        if c.heritage.is_some() || !c.decorators.is_empty() {
            return None;
        }
        let mut methods = vec![];
        let mut constructor = None;
        let mut initial = BTreeMap::new();
        for element in &c.body.body {
            if let ClassElement::PropertyDefinition(p) = element
                && !p.r#static
                && let Some(value) = &p.value
            {
                initial.insert(key(&p.key)?, unwrap_ts(value));
            }
            let ClassElement::MethodDefinition(m) = element else { continue };
            if m.r#static {
                continue;
            }
            if !m.decorators.is_empty() || m.kind == MethodDefinitionKind::Set {
                return None;
            }
            if m.kind == MethodDefinitionKind::Constructor {
                constructor = Some(m.value.as_ref());
                for s in statements(&m.value)? {
                    let (name, value) = write(s)?;
                    if initial.insert(name, value).is_some() {
                        return None;
                    }
                }
            } else if let Some(name) = key(&m.key) {
                methods.push(Method { name, function: &m.value, public: matches!(m.accessibility, None | Some(TSAccessibility::Public)) });
            }
        }
        Some(Self { name: c.id.as_ref()?.name.as_str(), methods, constructor: constructor?, initial })
    }

    fn factory(f: &'a Function<'a>) -> Option<Self> {
        let [ret] = statements(f)? else { return None };
        let Expression::ObjectExpression(obj) = returned(ret)? else { return None };
        let mut methods = vec![];
        let mut initial = BTreeMap::new();
        for p in &obj.properties {
            match p {
                ObjectPropertyKind::MethodProperty(p) => methods.push(Method { name: key(&p.key)?, function: &p.value, public: true }),
                ObjectPropertyKind::ObjectProperty(p) => {
                    initial.insert(key(&p.key)?, unwrap_ts(&p.value));
                }
                ObjectPropertyKind::SpreadProperty(_) => return None,
            }
        }
        Some(Self { name: f.id.as_ref()?.name.as_str(), methods, constructor: f, initial })
    }

    fn function(&self, name: &str) -> Option<&'a Function<'a>> {
        Some(self.methods.iter().find(|m| m.name == name)?.function)
    }

    fn reader(&self, file: &File<'_>, text: &str, cache: &str, scanner: SymbolId) -> Option<(&'a str, Span)> {
        let raw = self.initial.get(text)?.get_identifier_reference()?.name.as_str();
        if !argument(self.constructor, raw) || self.initial.get(cache).is_some_and(|v| !v.is_undefined()) {
            return None;
        }
        let lazy = self.methods.iter().find(|m| {
            let Some([Statement::IfStatement(check), ret]) = statements(m.function) else { return false };
            let Some((lhs, rhs)) = binary(&check.test, StrictEquality) else { return false };
            let [init] = block(&check.consequent) else { return false };
            let Some((target, value)) = write(init) else { return false };
            let Some(c) = call(value, 2) else { return false };
            check.alternate.is_none()
                && field(lhs, cache)
                && rhs.is_undefined()
                && target == cache
                && file.symbol(&c.callee) == Some(scanner)
                && arg(c, 0).is_some_and(|e| field(e, text))
                && matches!(&c.arguments[1],Argument::BooleanLiteral(b) if b.value)
                && returned(ret).is_some_and(|e| field(e, cache))
        })?;
        if lazy.public {
            return Some((lazy.name, lazy.function.span));
        }
        self.methods.iter().find_map(|m| {
            let [ret] = statements(m.function)? else { return None };
            let result = returned(ret)?;
            let (name, _) = method(member(result, "length").unwrap_or(result), 0)?;
            (m.public && name == lazy.name).then_some((name, ret.span()))
        })
    }

    fn offset(&self, file: &File<'_>, name: &str, reader: &str, text: &str, line: &str) -> Option<&'a str> {
        let f = self.function(name)?;
        let pos = param(f, 0)?;
        let [load, Statement::IfStatement(bounds), base, Statement::IfStatement(first), next, clamp, ret] = statements(f)? else {
            return None;
        };
        let (starts, get) = variable(load)?;
        if method(get, 0)?.0 != reader {
            return None;
        }
        let (row, limit) = binary(&bounds.test, GreaterEqualThan)?;
        let Statement::IfStatement(negative) = bounds.alternate.as_ref()? else { return None };
        let (lower, zero) = binary(&negative.test, LessThan)?;
        let (origin, Expression::ComputedMemberExpression(at)) = variable(base)? else { return None };
        if !named(member(row, line)?, pos)
            || !length(limit, starts)
            || !row.content_eq(lower)
            || !zero.is_number_0()
            || negative.alternate.is_some()
            || !named(&at.object, starts)
            || !row.content_eq(unwrap_ts(&at.expression))
        {
            return None;
        }
        let (col, zero) = binary(&first.test, LessEqualThan)?;
        let Expression::StaticMemberExpression(column) = col else { return None };
        if !named(&column.object, pos)
            || column.property.name == line
            || !zero.is_number_0()
            || !named(returned(&first.consequent)?, origin)
            || first.alternate.is_some()
        {
            return None;
        }
        let (end, Expression::ConditionalExpression(bound)) = variable(next)? else { return None };
        let (after, len) = binary(&bound.test, LessThan)?;
        let Expression::ComputedMemberExpression(next_at) = &bound.consequent else { return None };
        let (offset, min) = variable(clamp)?;
        let min = call(min, 2)?;
        let (base, character) = binary(arg(min, 0)?, Addition)?;
        if !plus_one(after)?.content_eq(row)
            || !length(len, starts)
            || !named(&next_at.object, starts)
            || !after.content_eq(&next_at.expression)
            || !field(member(&bound.alternate, "length")?, text)
            || !min.callee.is_specific_member_access("Math", "min")
            || !named(base, origin)
            || !character.content_eq(col)
            || !named(arg(min, 1)?, end)
        {
            return None;
        }
        let (trim, c) = method(returned(ret)?, 2)?;
        if !named(arg(c, 0)?, offset) || !named(arg(c, 1)?, origin) {
            return None;
        }
        let f = self.function(trim)?;
        let [Statement::WhileStatement(w), ret] = statements(f)? else { return None };
        let Expression::LogicalExpression(l) = unwrap_ts(&w.test) else { return None };
        let (idx, start) = binary(&l.left, GreaterThan)?;
        let test = call(&l.right, 1)?;
        let code = call(arg(test, 0)?, 1)?;
        let (at, one) = binary(arg(code, 0)?, Subtraction)?;
        let [dec] = block(&w.body) else { return None };
        let i = param(f, 0)?;
        let AstKind::Function(sep) = file.declaration(&test.callee)? else { return None };
        let [sep_ret] = statements(sep)? else { return None };
        file.eol(returned(sep_ret)?, param(sep, 0)?)?;
        (l.operator == LogicalOperator::And
            && named(idx, i)
            && named(start, param(f, 1)?)
            && field(member(&code.callee, "charCodeAt")?, text)
            && named(at, i)
            && one.is_number_value(1.)
            && step(expr(dec)?, i, UpdateOperator::Decrement)
            && named(returned(ret)?, i))
        .then_some(column.property.name.as_str())
    }
}

fn line_of<'a>(e: &'a Expression<'a>, position: &Expression<'_>) -> Option<&'a str> {
    let e = if let Some(max) = call(e, 2) {
        if !max.callee.is_specific_member_access("Math", "max") || !arg(max, 1)?.is_number_0() {
            return None;
        }
        arg(max, 0)?
    } else {
        e
    };
    let Expression::StaticMemberExpression(m) = e else { return None };
    m.object.content_eq(position).then_some(m.property.name.as_str())
}

// An ordered range must pass through the normalizer unchanged.
fn ordered_range(f: &Function<'_>, from: &str, to: &str, row: &str, col: &str) -> Option<()> {
    let input = param(f, 0)?;
    let [a, b, Statement::IfStatement(check), ret] = statements(f)? else { return None };
    let (start, l) = variable(a)?;
    let (end, r) = variable(b)?;
    if !named(member(l, from)?, input) || !named(member(r, to)?, input) || !named(returned(ret)?, input) || check.alternate.is_some() {
        return None;
    }
    let Expression::LogicalExpression(or) = unwrap_ts(&check.test) else { return None };
    let Expression::LogicalExpression(and) = unwrap_ts(&or.right) else { return None };
    let compare = |e, op, key: &str| {
        let (a, b) = binary(e, op)?;
        (named(member(a, key)?, start) && named(member(b, key)?, end)).then_some(())
    };
    compare(&or.left, GreaterThan, row)?;
    compare(&and.left, StrictEquality, row)?;
    compare(&and.right, GreaterThan, col)?;
    (or.operator == LogicalOperator::Or && and.operator == LogicalOperator::And).then_some(())
}

// The witness supplies a plain event with text and range, omitting optional metadata.
fn accepts_edit(e: &Expression<'_>, event: &str, text: &str, range: &str) -> bool {
    match unwrap_ts(e) {
        Expression::LogicalExpression(l) => {
            let accepts = |part| accepts_edit(part, event, text, range);
            match l.operator {
                LogicalOperator::And => accepts(&l.left) && accepts(&l.right),
                LogicalOperator::Or => accepts(&l.left),
                _ => false,
            }
        }
        Expression::BinaryExpression(b) => match (b.operator, unwrap_ts(&b.left)) {
            (StrictInequality, lhs) => {
                (named(lhs, event) || member(lhs, range).is_some_and(|obj| named(obj, event)))
                    && (b.right.is_undefined() || matches!(b.right, Expression::NullLiteral(_)))
            }
            (StrictEquality, Expression::UnaryExpression(u)) => {
                u.operator == UnaryOperator::Typeof
                    && member(&u.argument, text).is_some_and(|obj| named(obj, event))
                    && b.right.is_specific_string_literal("string")
            }
            (StrictEquality, Expression::StaticMemberExpression(m)) => {
                named(&m.object, event) && m.property.name != text && m.property.name != range && b.right.is_undefined()
            }
            _ => false,
        },
        _ => false,
    }
}

struct Update<'a> {
    method: &'a Function<'a>,
    body: &'a [Statement<'a>],
    batch: Option<&'a str>,
    filter: Option<&'a CallExpression<'a>>,
}

impl<'a> Update<'a> {
    fn path(f: &'a Function<'a>) -> Option<Self> {
        let body = statements(f)?;
        let [Statement::ForOfStatement(each), tail @ ..] = body else { return Some(Self { method: f, body, batch: None, filter: None }) };
        let ForStatementLeft::VariableDeclaration(v) = &each.left else { return None };
        let [change] = v.declarations.as_slice() else { return None };
        let name = change.id.get_identifier_name()?.as_str();
        if !argument(f, each.right.get_identifier_reference()?.name.as_str()) || each.r#await {
            return None;
        }
        if let [version] = tail {
            let (_, value) = write(version)?;
            if !argument(f, value.get_identifier_reference()?.name.as_str()) {
                return None;
            }
        } else if !tail.is_empty() {
            return None;
        }
        let (body, filter) = match block(&each.body) {
            [Statement::IfStatement(check)] => {
                let c = call(&check.test, 1)?;
                if !named(arg(c, 0)?, name) {
                    return None;
                }
                (block(&check.consequent), Some(c))
            }
            body => (body, None),
        };
        Some(Self { method: f, body, batch: Some(name), filter })
    }

    fn endpoints(
        &self,
        file: &File<'_>,
        receiver: &Receiver<'_>,
        reader: &str,
        edit: &Edit<'_>,
        before: &[Statement<'_>],
        lines: &[Statement<'_>],
    ) -> Option<()> {
        if let Some(change) = self.batch {
            let Expression::StaticMemberExpression(insert) = edit.insert else { return None };
            if !named(&insert.object, change) {
                return None;
            }
        } else if !argument(self.method, edit.insert.get_identifier_reference()?.name.as_str()) {
            return None;
        }
        if before.is_empty() && lines.is_empty() && self.batch.is_none() {
            return (argument(self.method, edit.start) && argument(self.method, edit.end)).then_some(());
        }
        let [lo, hi] = lines else { return None };
        let [prefix @ .., start, end] = before else { return None };
        let (i, a) = variable(start)?;
        let (j, b) = variable(end)?;
        let (offset, a) = method(a, 1)?;
        let (other, b) = method(b, 1)?;
        let (a, b) = (arg(a, 0)?, arg(b, 0)?);
        if i != edit.start || j != edit.end || offset != other || a.content_eq(b) {
            return None;
        }
        let line = line_of(variable(lo)?.1, a)?;
        if line != line_of(variable(hi)?.1, b)? {
            return None;
        }
        let column = receiver.offset(file, offset, reader, edit.text, line)?;
        match prefix {
            [] if self.batch.is_none() => {
                if !argument(self.method, a.get_identifier_reference()?.name.as_str())
                    || !argument(self.method, b.get_identifier_reference()?.name.as_str())
                {
                    return None;
                }
            }
            [range] => {
                let (name, value) = variable(range)?;
                let normalize = call(value, 1);
                let input = normalize.map_or(Some(value), |c| arg(c, 0))?;
                let Expression::StaticMemberExpression(input) = input else { return None };
                let (Expression::StaticMemberExpression(l), Expression::StaticMemberExpression(r)) = (a, b) else { return None };
                let Expression::StaticMemberExpression(insert) = edit.insert else { return None };
                let range_key = input.property.name.as_str();
                let text_key = insert.property.name.as_str();
                if range_key == text_key || !named(&input.object, self.batch?) || !named(&l.object, name) || !named(&r.object, name) {
                    return None;
                }
                if let Some(c) = normalize {
                    let AstKind::Function(f) = file.declaration(&c.callee)? else { return None };
                    ordered_range(f, l.property.name.as_str(), r.property.name.as_str(), line, column)?;
                }
                if let Some(test) = self.filter {
                    let Expression::StaticMemberExpression(m) = &test.callee else { return None };
                    let AstKind::Class(class) = file.declaration(&m.object)? else { return None };
                    let predicate = class.body.body.iter().find_map(|el| match el {
                        ClassElement::MethodDefinition(f) if f.r#static && f.key.is_specific_id(m.property.name.as_str()) => Some(&f.value),
                        _ => None,
                    })?;
                    let [alias, ret] = statements(predicate)? else { return None };
                    let (event, source) = variable(alias)?;
                    if !named(source, param(predicate, 0)?) || !accepts_edit(returned(ret)?, event, text_key, range_key) {
                        return None;
                    }
                }
            }
            _ => return None,
        }
        Some(())
    }

    fn verify(
        &self,
        file: &File<'_>,
        receiver: &Receiver<'_>,
        edit: &Edit<'_>,
        idx: usize,
        sites: &mut Vec<StudySite>,
    ) -> Option<Invalidation> {
        let [guards_and_lines @ .., alias, added, apply, delta, translate] = &self.body[idx + 1..] else { return None };
        let (cache, ref_expr) = variable(alias)?;
        let Expression::StaticMemberExpression(m) = ref_expr else { return None };
        let field = m.property.name.as_str();
        if !matches!(m.object, Expression::ThisExpression(_)) || edit.text == field {
            return None;
        }
        let (new, scan) = variable(added)?;
        let c = call(scan, 3)?;
        if !arg(c, 0)?.content_eq(edit.insert)
            || !matches!(&c.arguments[1],Argument::BooleanLiteral(b) if !b.value)
            || !named(arg(c, 2)?, edit.start)
        {
            return None;
        }
        let AstKind::Function(scanner) = file.declaration(&c.callee)? else { return None };
        file.scanner(scanner)?;
        let (reader, observer) = receiver.reader(file, edit.text, field, file.symbol(&c.callee)?)?;
        let (guards, lines) = if idx == 0 {
            (guards_and_lines, &[][..])
        } else {
            guards_and_lines.split_at_checked(guards_and_lines.len().checked_sub(2)?)?
        };
        self.endpoints(file, receiver, reader, edit, &self.body[..idx], lines)?;
        let (lo, hi) = if let [lo, hi] = lines {
            (variable(lo)?.0, variable(hi)?.0)
        } else {
            // A direct offset API can also take the matching start and end line numbers.
            let (lo, hi) = (param(self.method, 3)?, param(self.method, 4)?);
            if named(edit.insert, edit.start)
                || named(edit.insert, edit.end)
                || [lo, hi].iter().any(|name| *name == edit.start || *name == edit.end || named(edit.insert, name))
            {
                return None;
            }
            (lo, hi)
        };
        let policy = edit.guard(file, guards, field, self.batch.is_some())?;
        let splice = Splice { cache, added: new, lo, hi };
        let span = splice.apply(apply)?;
        edit.delta(delta)?;
        splice.translate(translate, variable(delta)?.0)?;
        if self.batch.is_some()
            && let [_, tail] = statements(self.method)?
        {
            let (target, _) = write(tail)?;
            if target == field || target == edit.text {
                return None;
            }
        }
        sites[0] = file.site(span, "Splice only the inserted text's starts");
        sites.push(file.site(scanner.span, "Full scan consumes CRLF as one delimiter"));
        sites.push(file.site(observer, "Public reader observes the cached starts"));
        Some(policy)
    }
}

pub(crate) fn extract(program: &Program) -> Vec<Document> {
    let mut docs = vec![];
    for source in &program.files {
        if source.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&source.path) else { continue };
        if !text.contains("charCodeAt") || !text.contains("push") || !(text.contains("substring") || text.contains("slice")) {
            continue;
        }
        let allocator = Allocator::default();
        let path = source.path.as_str();
        let parsed = Parser::new(&allocator, text, SourceType::from_path(path).unwrap_or_default()).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let sem = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let scope = sem.scoping();
        let hazard = detect_hazard(&sem)
            || scope.symbol_ids().any(|id| matches!(scope.symbol_name(id), "Math" | "String" | "Array" | "undefined"))
            || sem.nodes().iter().any(|node| {
                let AstKind::AssignmentExpression(a) = node.kind() else { return false };
                a.left
                    .as_simple_assignment_target()
                    .and_then(|lhs| lhs.as_member_expression())
                    .is_some_and(|m| named(m.object(), "Math") || m.object().is_specific_member_access("String", "prototype"))
            });
        let file = File { sem: &sem, path, text, lines: LineIndex::new(text), hazard };
        for node in sem.nodes().iter() {
            let receiver = match node.kind() {
                AstKind::Class(c) => Receiver::class(c),
                AstKind::Function(f) => Receiver::factory(f),
                _ => continue,
            };
            let Some(receiver) = receiver else { continue };
            for m in receiver.methods.iter().filter(|m| m.public) {
                let Some(update) = Update::path(m.function) else { continue };
                let Some((idx, edit)) = update.body.iter().enumerate().find_map(|(i, s)| Some((i, replacement(s)?))) else { continue };
                let mut sites = vec![file.site(update.body[idx].span(), "Incremental document edit")];
                let policy = if file.hazard {
                    Err("Shadowed or modified intrinsic")
                } else {
                    update.verify(&file, &receiver, &edit, idx, &mut sites).ok_or("Cannot establish a live CRLF cache, edit and reader")
                };
                docs.push(Document {
                    id: format!("{}:{}:{}", path, receiver.name, m.name),
                    digest: format!("{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes())),
                    sites,
                    policy,
                });
            }
        }
    }
    docs
}
