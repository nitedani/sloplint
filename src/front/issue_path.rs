//! Recognize the nonempty branch of an issue formatter, including a local get-or-create factory.
use super::generated_encoder::{detect_hazard, unwrap_ts};
use super::local::{Cx, LineIndex};
use crate::model::{ChildLookup, FileKind, IssueWalk, PathSource};
use oxc_ast::AstKind;
use oxc_ast::ast::*;
use oxc_semantic::{Semantic, SymbolId};
use oxc_span::{ContentEq, GetSpan};

pub fn extract(cx: &Cx) -> Vec<IssueWalk> {
    if cx.kind != FileKind::Source || !cx.text().contains("push") || !cx.text().contains("while") {
        return Vec::new();
    }
    walks(cx.semantic, cx.text())
}

pub(super) fn walks(sem: &Semantic<'_>, text: &str) -> Vec<IssueWalk> {
    if detect_hazard(sem)
        || sem.nodes().iter().any(|node| match node.kind() {
            AstKind::CallExpression(c) => c
                .arguments
                .first()
                .and_then(Argument::as_expression)
                .is_some_and(|e| member(e, "prototype").is_some_and(|obj| named(obj, "Object"))),
            AstKind::AssignmentExpression(a) => {
                a.left.as_simple_assignment_target().and_then(|lhs| lhs.as_member_expression()).is_some_and(|m| named(m.object(), "Object"))
            }
            _ => false,
        })
    {
        return Vec::new();
    }
    let lines = LineIndex::new(text);
    sem.nodes()
        .iter()
        .filter_map(|node| {
            let AstKind::IfStatement(branch) = node.kind() else { return None };
            walk(sem, branch, &lines, text)
        })
        .collect()
}

fn ident<'a>(e: &'a Expression<'a>) -> Option<&'a str> {
    Some(unwrap_ts(e).get_identifier_reference()?.name.as_str())
}

fn named(e: &Expression<'_>, name: &str) -> bool {
    ident(e) == Some(name)
}

fn symbol(sem: &Semantic<'_>, e: &Expression<'_>) -> Option<SymbolId> {
    let id = unwrap_ts(e).get_identifier_reference()?;
    sem.scoping().get_reference(id.reference_id.get()?).symbol_id()
}

fn binding<'a>(sem: &Semantic<'a>, e: &Expression<'_>) -> Option<AstKind<'a>> {
    let sym = symbol(sem, e)?;
    if sem.scoping().get_resolved_references(sym).any(|r| r.is_write()) {
        return None;
    }
    Some(sem.nodes().kind(sem.scoping().symbol_declaration(sym)))
}

fn member<'a>(e: &'a Expression<'a>, key: &str) -> Option<&'a Expression<'a>> {
    let Expression::StaticMemberExpression(m) = unwrap_ts(e) else { return None };
    (m.property.name == key && !m.optional).then_some(&m.object)
}

fn call<'a>(e: &'a Expression<'a>, arity: usize) -> Option<&'a CallExpression<'a>> {
    let Expression::CallExpression(c) = unwrap_ts(e) else { return None };
    (!c.optional && c.arguments.len() == arity).then_some(c)
}

fn builtin(c: &CallExpression<'_>, name: &str) -> bool {
    member(&c.callee, name).is_some_and(|obj| named(obj, "Object"))
}

fn number(e: &Expression<'_>, n: f64) -> bool {
    matches!(unwrap_ts(e), Expression::NumericLiteral(lit) if lit.value == n)
}

fn binary<'a>(e: &'a Expression<'a>, op: BinaryOperator) -> Option<(&'a Expression<'a>, &'a Expression<'a>)> {
    let Expression::BinaryExpression(b) = unwrap_ts(e) else { return None };
    (b.operator == op).then_some((&b.left, &b.right))
}

fn block<'a>(s: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match s {
        Statement::BlockStatement(b) => &b.body,
        _ => std::slice::from_ref(s),
    }
}

fn one<'a>(s: &'a Statement<'a>) -> Option<&'a Statement<'a>> {
    let [only] = block(s) else { return None };
    Some(only)
}

fn expr<'a>(s: &'a Statement<'a>) -> Option<&'a Expression<'a>> {
    let Statement::ExpressionStatement(s) = one(s)? else { return None };
    Some(unwrap_ts(&s.expression))
}

fn variable<'a>(s: &'a Statement<'a>, kind: VariableDeclarationKind) -> Option<(&'a str, &'a Expression<'a>)> {
    let Statement::VariableDeclaration(v) = s else { return None };
    let [d] = v.declarations.as_slice() else { return None };
    (v.kind == kind).then_some((d.id.get_identifier_name()?.as_str(), unwrap_ts(d.init.as_ref()?)))
}

fn error_array(e: &Expression<'_>, field: &str) -> bool {
    let Expression::ObjectExpression(obj) = unwrap_ts(e) else { return false };
    matches!(obj.properties.as_slice(), [ObjectPropertyKind::ObjectProperty(p)]
        if matches!(&p.key,PropertyKey::StaticIdentifier(k) if k.name==field)
        && matches!(unwrap_ts(&p.value),Expression::ArrayExpression(a) if a.elements.is_empty()))
}

fn null_object(e: &Expression<'_>) -> bool {
    call(e, 1).is_some_and(|c| builtin(c, "create") && matches!(c.arguments[0], Argument::NullLiteral(_)))
}

fn allocation(e: &Expression<'_>, field: &str) -> Option<bool> {
    if error_array(e, field) {
        return Some(false);
    }
    let c = call(e, 2)?;
    (builtin(c, "assign") && null_object(c.arguments[0].as_expression()?) && error_array(c.arguments[1].as_expression()?, field))
        .then_some(true)
}

struct Push<'a> {
    target: &'a Expression<'a>,
    field: &'a str,
    mapper: &'a Expression<'a>,
    issue: &'a Expression<'a>,
}

fn push<'a>(s: &'a Statement<'a>) -> Option<Push<'a>> {
    let c = call(expr(s)?, 1)?;
    let Expression::StaticMemberExpression(errors) = unwrap_ts(member(&c.callee, "push")?) else { return None };
    let map = call(c.arguments[0].as_expression()?, 1)?;
    Some(Push {
        target: unwrap_ts(&errors.object),
        field: errors.property.name.as_str(),
        mapper: &map.callee,
        issue: map.arguments[0].as_expression()?,
    })
}

// Only bypass recursive issue variants. A filter on the path could exclude the witness.
fn ordinary_route(
    sem: &Semantic<'_>,
    each: &ForOfStatement<'_>,
    branch: &IfStatement<'_>,
    path: &Expression<'_>,
    issue: SymbolId,
    field: &str,
) -> Option<()> {
    let mut statements = block(&each.body);
    loop {
        if let [copy, Statement::IfStatement(check)] = statements {
            let AstKind::VariableDeclarator(d) = binding(sem, path)? else { return None };
            return (check.span == branch.span
                && copy.span().contains_inclusive(d.span)
                && variable(copy, VariableDeclarationKind::Const).is_some())
            .then_some(());
        }
        let [Statement::IfStatement(check)] = statements else { return None };
        if check.span == branch.span {
            return matches!(path, Expression::StaticMemberExpression(_)).then_some(());
        }
        let test = match unwrap_ts(&check.test) {
            Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => &l.left,
            other => other,
        };
        let (tag, value) = binary(test, BinaryOperator::StrictEquality)?;
        let Expression::StaticMemberExpression(m) = unwrap_ts(tag) else { return None };
        if m.property.name == field || symbol(sem, &m.object) != Some(issue) || !matches!(value, Expression::StringLiteral(_)) {
            return None;
        }
        statements = block(check.alternate.as_ref()?);
    }
}

fn path_source(sem: &Semantic<'_>, branch: &IfStatement<'_>, path: &Expression<'_>, issue: &Expression<'_>) -> Option<PathSource> {
    let (source, access) = if let Expression::Identifier(_) = path {
        let AstKind::VariableDeclarator(d) = binding(sem, path)? else { return None };
        let Expression::ArrayExpression(a) = unwrap_ts(d.init.as_ref()?) else { return None };
        let [ArrayExpressionElement::SpreadElement(prefix), ArrayExpressionElement::SpreadElement(tail)] = a.elements.as_slice() else {
            return None;
        };
        let AstKind::FormalParameter(p) = binding(sem, &prefix.argument)? else { return None };
        if !matches!(p.initializer.as_deref(),Some(Expression::ArrayExpression(a)) if a.elements.is_empty()) {
            return None;
        }
        (PathSource::Copied, &tail.argument)
    } else {
        (PathSource::Issue, path)
    };
    let Expression::StaticMemberExpression(m) = unwrap_ts(access) else { return None };
    let sym = symbol(sem, issue)?;
    if m.optional || symbol(sem, &m.object) != Some(sym) {
        return None;
    }
    let decl = sem.scoping().symbol_declaration(sym);
    let loop_node = sem.nodes().ancestors(decl).find(|n| matches!(n.kind(), AstKind::ForOfStatement(_)))?;
    let AstKind::ForOfStatement(each) = loop_node.kind() else { return None };
    let input = match &each.right {
        Expression::StaticMemberExpression(m) => &m.object,
        other => other,
    };
    if !matches!(input, Expression::ThisExpression(_)) && !matches!(binding(sem, input)?, AstKind::FormalParameter(_)) {
        return None;
    }
    ordinary_route(sem, each, branch, path, sym, m.property.name.as_str())?;
    let AstKind::VariableDeclarator(d) = binding(sem, issue)? else { return None };
    if d.init.is_some() || !each.left.span().contains_inclusive(d.span) {
        return None;
    }
    Some(source)
}

fn walk(sem: &Semantic<'_>, branch: &IfStatement<'_>, lines: &LineIndex<'_>, text: &str) -> Option<IssueWalk> {
    let [cursor, index, Statement::WhileStatement(w)] = block(branch.alternate.as_ref()?) else { return None };
    let (len, zero) = binary(&branch.test, BinaryOperator::StrictEquality)?;
    let path = unwrap_ts(member(len, "length")?);
    let empty = push(&branch.consequent)?;
    let field = empty.field;
    if matches!(field, "__proto__" | "valueOf" | "toString" | "constructor" | "a" | "b" | "length" | "name" | "prototype") {
        return None;
    }
    let (curr, root) = variable(cursor, VariableDeclarationKind::Let)?;
    let (i, start) = variable(index, VariableDeclarationKind::Let)?;
    let (counter, bound) = binary(&w.test, BinaryOperator::LessThan)?;
    if !number(zero, 0.) || !number(start, 0.) || !named(counter, i) || !bound.content_eq(len) || !root.content_eq(empty.target) {
        return None;
    }
    let source = path_source(sem, branch, path, empty.issue)?;
    let AstKind::VariableDeclarator(root_decl) = binding(sem, root)? else { return None };
    let init = root_decl.init.as_ref()?;
    let null_root = allocation(init, field).or_else(|| null_object(init).then_some(true))?;
    let mut initialized = !null_object(init);
    let mut returned = false;
    for r in sem.scoping().get_resolved_references(symbol(sem, root)?) {
        let span = sem.nodes().kind(r.node_id()).span();
        if span == root.span() || span == empty.target.span() {
            continue;
        }
        match sem.nodes().parent_kind(r.node_id()) {
            AstKind::ReturnStatement(ret) if ret.span.start >= w.span.end => returned = true,
            AstKind::StaticMemberExpression(m) if !initialized && m.property.name == field && span.start < branch.span.start => {
                let AstKind::AssignmentExpression(a) = sem.nodes().parent_kind(m.node_id.get()) else { return None };
                initialized = a.operator == AssignmentOperator::Assign
                    && matches!(unwrap_ts(&a.right),Expression::ArrayExpression(arr) if arr.elements.is_empty());
            }
            _ => return None,
        }
    }
    if !initialized || !returned || root_decl.span.start >= branch.span.start {
        return None;
    }
    let [key, terminal, body @ .., inc] = block(&w.body) else { return None };
    let (el, access) = variable(key, VariableDeclarationKind::Const)?;
    let (last, test) = variable(terminal, VariableDeclarationKind::Const)?;
    let Expression::ComputedMemberExpression(read) = access else { return None };
    let (lhs, rhs) = binary(test, BinaryOperator::StrictEquality)?;
    let (size, unit) = binary(rhs, BinaryOperator::Subtraction)?;
    let Expression::UpdateExpression(update) = expr(inc)? else { return None };
    if !read.object.content_eq(path)
        || !named(&read.expression, i)
        || !named(lhs, i)
        || !size.content_eq(len)
        || !number(unit, 1.)
        || update.operator != UpdateOperator::Increment
        || !matches!(&update.argument, SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if id.name==i)
    {
        return None;
    }
    let locals = [curr, i, el, last];
    if locals.contains(&ident(empty.issue)?) || locals.contains(&ident(empty.mapper)?) || ident(path).is_some_and(|p| locals.contains(&p)) {
        return None;
    }
    let slot = Slot { object: curr, key: el };
    let (child, append, indexed) = slot.steps(sem, body, last, field)?;
    let end = push(append)?;
    if end.field != field
        || !end.mapper.content_eq(empty.mapper)
        || !end.issue.content_eq(empty.issue)
        || !(if indexed { slot.read(end.target) } else { named(end.target, curr) })
    {
        return None;
    }
    let mapper = binding(sem, empty.mapper)?;
    if !matches!(mapper, AstKind::FormalParameter(_) | AstKind::VariableDeclarator(_)) {
        return None;
    }
    let span = |s: oxc_span::Span| lines.span(s.start, s.end);
    Some(IssueWalk {
        span: lines.span(cursor.span().start, w.span.end),
        lookup_span: span(body[0].span()),
        push_span: span(append.span()),
        lookup: child.lookup,
        null_root,
        null_child: child.null,
        defines_proto: child.defines_proto,
        source,
        root: ident(root)?.into(),
        path: path.span().source_text(text).into(),
        issue: ident(empty.issue)?.into(),
        mapper: ident(empty.mapper)?.into(),
        errors: field.into(),
    })
}

#[derive(PartialEq)]
struct Child {
    lookup: ChildLookup,
    null: bool,
    defines_proto: bool,
}

struct Slot<'a> {
    object: &'a str,
    key: &'a str,
}

impl Slot<'_> {
    fn read(&self, e: &Expression<'_>) -> bool {
        matches!(unwrap_ts(e),Expression::ComputedMemberExpression(m) if named(&m.object,self.object) && named(&m.expression,self.key))
    }

    fn store<'a>(&self, s: &'a Statement<'a>) -> Option<&'a AssignmentExpression<'a>> {
        let Expression::AssignmentExpression(a) = expr(s)? else { return None };
        let AssignmentTarget::ComputedMemberExpression(m) = &a.left else { return None };
        (named(&m.object, self.object) && named(&m.expression, self.key)).then_some(a)
    }

    fn steps<'a>(
        &self,
        sem: &Semantic<'a>,
        body: &'a [Statement<'a>],
        last: &str,
        field: &str,
    ) -> Option<(Child, &'a Statement<'a>, bool)> {
        if let [Statement::IfStatement(branch), advance] = body {
            let Expression::UnaryExpression(test) = unwrap_ts(&branch.test) else { return None };
            if test.operator != UnaryOperator::LogicalNot || !named(&test.argument, last) || !self.read(self.advance(advance)?) {
                return None;
            }
            let [store, append] = block(branch.alternate.as_ref()?) else { return None };
            let child = self.initialize(store, field)?;
            return (child == self.initialize(&branch.consequent, field)?).then_some((child, append, true));
        }
        let [steps @ .., Statement::IfStatement(terminal)] = body else { return None };
        if !named(&terminal.test, last) || terminal.alternate.is_some() {
            return None;
        }
        let child = match steps {
            [store, advance] if self.read(self.advance(advance)?) => self.initialize(store, field)?,
            [advance] => self.factory(sem, self.advance(advance)?, field)?,
            _ => return None,
        };
        Some((child, one(&terminal.consequent)?, false))
    }

    fn advance<'a>(&self, s: &'a Statement<'a>) -> Option<&'a Expression<'a>> {
        let Expression::AssignmentExpression(a) = expr(s)? else { return None };
        (a.operator == AssignmentOperator::Assign
            && matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name==self.object))
        .then_some(&a.right)
    }

    fn initialize(&self, s: &Statement<'_>, field: &str) -> Option<Child> {
        if let Statement::IfStatement(branch) = one(s)? {
            return self.guard(branch, |e| allocation(e, field));
        }
        let a = self.store(s)?;
        let (lookup, init) = match a.operator {
            AssignmentOperator::LogicalNullish => (ChildLookup::NullishAssign, &a.right),
            AssignmentOperator::LogicalOr => (ChildLookup::OrdinaryLookup, &a.right),
            AssignmentOperator::Assign => {
                let Expression::LogicalExpression(l) = unwrap_ts(&a.right) else { return None };
                if !self.read(&l.left) {
                    return None;
                }
                let lookup = match l.operator {
                    LogicalOperator::Or => ChildLookup::OrdinaryLookup,
                    LogicalOperator::Coalesce => ChildLookup::NullishAssign,
                    _ => return None,
                };
                (lookup, &l.right)
            }
            _ => return None,
        };
        Some(Child { lookup, null: allocation(init, field)?, defines_proto: false })
    }

    fn factory(&self, sem: &Semantic<'_>, e: &Expression<'_>, field: &str) -> Option<Child> {
        let c = call(e, 3)?;
        if !self.args(c) {
            return None;
        }
        let Expression::ArrowFunctionExpression(make) = unwrap_ts(c.arguments[2].as_expression()?) else { return None };
        if make.r#async || !make.params.items.is_empty() || make.params.rest.is_some() {
            return None;
        }
        let null = allocation(make.body.as_expression()?, field)?;
        let AstKind::Function(f) = binding(sem, &c.callee)? else { return None };
        let [obj, key, create] = f.params.items.as_slice() else { return None };
        if f.r#async || f.generator || f.params.rest.is_some() || f.params.items.iter().any(|p| p.initializer.is_some()) {
            return None;
        }
        let slot = Slot { object: obj.pattern.get_identifier_name()?.as_str(), key: key.pattern.get_identifier_name()?.as_str() };
        let maker = create.pattern.get_identifier_name()?;
        let [Statement::IfStatement(branch), Statement::ReturnStatement(ret)] = f.body.as_ref()?.statements.as_slice() else { return None };
        if !slot.read(ret.argument.as_ref()?) {
            return None;
        }
        slot.guard(branch, |e| named(&call(e, 0)?.callee, maker.as_str()).then_some(null))
    }

    fn args(&self, c: &CallExpression<'_>) -> bool {
        c.arguments[0].as_expression().is_some_and(|e| named(e, self.object))
            && c.arguments[1].as_expression().is_some_and(|e| named(e, self.key))
    }

    fn missing(&self, e: &Expression<'_>) -> Option<ChildLookup> {
        let (test, explicit_false) = match unwrap_ts(e) {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => (unwrap_ts(&u.argument), false),
            Expression::BinaryExpression(b)
                if b.operator == BinaryOperator::StrictEquality && matches!(&b.right,Expression::BooleanLiteral(v) if !v.value) =>
            {
                (unwrap_ts(&b.left), true)
            }
            _ => return None,
        };
        if !explicit_false && self.read(test) {
            return Some(ChildLookup::OrdinaryLookup);
        }
        if let Some((key, obj)) = binary(test, BinaryOperator::In) {
            return (named(key, self.key) && named(obj, self.object)).then_some(ChildLookup::InOperator);
        }
        let c = call(test, 2)?;
        if !self.args(c) {
            return None;
        }
        if !explicit_false && builtin(c, "getOwnPropertyDescriptor") {
            return Some(ChildLookup::OwnPropertyDescriptor);
        }
        if builtin(c, "hasOwn") {
            return Some(ChildLookup::OwnPropertyCheck);
        }
        let obj = member(member(member(&c.callee, "call")?, "hasOwnProperty")?, "prototype")?;
        named(obj, "Object").then_some(ChildLookup::OwnPropertyCheck)
    }

    fn guard(&self, b: &IfStatement<'_>, allocate: impl Fn(&Expression<'_>) -> Option<bool>) -> Option<Child> {
        if b.alternate.is_some() {
            return None;
        }
        let lookup = self.missing(&b.test)?;
        let assign = |s: &Statement<'_>| {
            let a = self.store(s)?;
            (a.operator == AssignmentOperator::Assign).then_some(allocate(&a.right)?)
        };
        let s = one(&b.consequent)?;
        let (null, defines_proto) = if let Statement::IfStatement(proto) = s {
            let (key, value) = binary(&proto.test, BinaryOperator::StrictEquality)?;
            if !named(key, self.key) || !matches!(value,Expression::StringLiteral(v) if v.value=="__proto__") {
                return None;
            }
            let null = assign(proto.alternate.as_ref()?)?;
            if allocate(self.descriptor(&proto.consequent)?)? != null {
                return None;
            }
            (null, true)
        } else if let Some(value) = self.descriptor(s) {
            (allocate(value)?, true)
        } else {
            (assign(s)?, false)
        };
        Some(Child { lookup, null, defines_proto })
    }

    fn descriptor<'a>(&self, s: &'a Statement<'a>) -> Option<&'a Expression<'a>> {
        let c = call(expr(s)?, 3)?;
        if !builtin(c, "defineProperty") || !self.args(c) {
            return None;
        }
        let Expression::ObjectExpression(obj) = unwrap_ts(c.arguments[2].as_expression()?) else { return None };
        let mut flags = std::collections::BTreeSet::new();
        let mut value = None;
        for prop in &obj.properties {
            let ObjectPropertyKind::ObjectProperty(p) = prop else { return None };
            let PropertyKey::StaticIdentifier(k) = &p.key else { return None };
            match k.name.as_str() {
                "value" => value = Some(&p.value),
                "writable" | "enumerable" | "configurable" if matches!(&p.value,Expression::BooleanLiteral(v) if v.value) => {
                    flags.insert(k.name.as_str());
                }
                _ => return None,
            }
        }
        (obj.properties.len() == 4 && flags.len() == 3).then_some(value?)
    }
}
