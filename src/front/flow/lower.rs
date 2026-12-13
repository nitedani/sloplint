//! One function body to a `FlowBody`: every statement and expression to ops in basic blocks, with
//! explicit edges for `&&`, `||`, `??`, `?:`, optional chains, loops, labels and `switch`, and an
//! unwind edge from each block to the handler a throw inside it reaches. A `finally` is lowered once
//! per way into it, so `return`, `break` and `continue` across it run it on their own path.

use super::{Atoms, Variables};
use crate::finding::Span;
use crate::front::extract::ImportBindings;
use crate::front::functions::Owners;
use crate::front::local::Cx;
use crate::model::{
    AllocKind, Arg, Atom, BinOp, Block, BlockId, CalleeRef, Claim, Cmp, Const, FlowBody, Function, Key, Local, LocalInfo, Op, Piece,
    RegexLiteral, Slot, Term, Test, TyTag, UnOp,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayAssignmentTargetElement, ArrayExpressionElement, ArrowFunctionBody, AssignmentExpression, AssignmentTarget,
    AssignmentTargetMaybeDefault, AssignmentTargetProperty, BindingPattern, BlockStatement, CallExpression, ChainElement, Class,
    ClassElement, Expression, ForStatementInit, ForStatementLeft, FormalParameters, IdentifierReference, JSXAttributeItem,
    JSXAttributeName, JSXAttributeValue, JSXChild, JSXElement, JSXElementName, JSXExpression, JSXFragment, JSXMemberExpressionObject,
    MemberExpression, ObjectPropertyKind, PropertyKey, SimpleAssignmentTarget, Statement, SwitchStatement, TSType, TSTypeName,
    TemplateLiteral, TryStatement, VariableDeclaration, VariableDeclarationKind,
};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator, LogicalOperator, UnaryOperator, UpdateOperator};
use std::collections::HashMap;

/// A cooked string's text (`JSStr`, which `oxc_ast` does not re-export); lone surrogates as
/// replacement characters.
macro_rules! cooked {
    ($text:expr) => {{
        let text = $text;
        text.as_str().map_or_else(|| text.display().to_string(), str::to_string)
    }};
}

/// Per function, a local for every variable it declares: parameters given as a name take their
/// argument's slot, the rest follow `this` in the order the binder declared them.
pub fn variables(cx: &Cx, owners: &Owners, count: usize) -> Variables {
    let scoping = cx.semantic.scoping();
    let mut vars: Variables = vec![HashMap::new(); count];
    let mut next = vec![0u32; count];
    for (f, node) in owners.nodes.iter().enumerate() {
        let Some(params) = params_of(cx.semantic.nodes().kind(*node)) else { continue };
        let mut slot = 0;
        for param in &params.items {
            if let BindingPattern::BindingIdentifier(id) = &param.pattern
                && let Some(symbol) = id.symbol_id.get()
            {
                vars[f].insert(symbol, slot);
            }
            slot += 1;
        }
        if let Some(rest) = &params.rest {
            if let BindingPattern::BindingIdentifier(id) = &rest.rest.argument
                && let Some(symbol) = id.symbol_id.get()
            {
                vars[f].insert(symbol, slot);
            }
            slot += 1;
        }
        next[f] = slot + 1;
    }
    for symbol in scoping.symbol_ids() {
        if !scoping.symbol_flags(symbol).is_value() {
            continue;
        }
        let Some(f) = owners.of(scoping.symbol_declaration(symbol)) else { continue };
        if let std::collections::hash_map::Entry::Vacant(entry) = vars[f].entry(symbol) {
            entry.insert(next[f]);
            next[f] += 1;
        }
    }
    vars
}

fn params_of<'a>(kind: AstKind<'a>) -> Option<&'a FormalParameters<'a>> {
    match kind {
        AstKind::Function(f) => Some(&f.params),
        AstKind::ArrowFunctionExpression(f) => Some(&f.params),
        _ => None,
    }
}

/// What the lowering of one file shares between its functions.
pub struct File<'b> {
    pub owners: &'b Owners,
    pub vars: &'b Variables,
    pub bindings: &'b ImportBindings,
    pub functions: &'b [Function],
    /// Each function's index by its span.
    pub by_span: HashMap<(u32, u32), usize>,
}

pub fn function(cx: &Cx, file: &File, index: usize, atoms: &mut Atoms, regexes: &mut Vec<RegexLiteral>) -> FlowBody {
    let kind = file.owners.nodes.get(index).map(|node| cx.semantic.nodes().kind(*node));
    let calls = file
        .functions
        .get(index)
        .into_iter()
        .flat_map(|f| &f.calls)
        .enumerate()
        .map(|(i, c)| ((c.span.start, c.span.end), i as u32))
        .collect();
    let mut b = Builder {
        cx,
        file,
        index,
        calls,
        atoms,
        regexes,
        locals: Vec::new(),
        blocks: Vec::new(),
        current: 0,
        unwind: None,
        jumps: Vec::new(),
        finallys: Vec::new(),
        label: None,
        opaque: false,
        ops: 0,
        handlers: Vec::new(),
        array_lengths: Default::default(),
        export_bindings: Default::default(),
        rest: false,
        accessor: None,
    };
    let Some(kind) = kind else {
        b.temp(TyTag::Unknown);
        b.current = b.new_block();
        let program = cx.semantic.nodes().program();
        b.statements(&program.body);
        b.terminate(Term::Return(None), b.span(program.span.end, program.span.end));
        return b.finish();
    };
    use oxc_ast::ast::{MethodDefinitionKind, ObjectMethodKind};
    b.accessor = match cx.parent(file.owners.nodes[index]).1 {
        AstKind::MethodDefinition(m) if m.kind == MethodDefinitionKind::Get => Some(crate::model::Accessor::Get),
        AstKind::MethodDefinition(m) if m.kind == MethodDefinitionKind::Set => Some(crate::model::Accessor::Set),
        AstKind::ObjectMethodProperty(m) if m.kind == ObjectMethodKind::Get => Some(crate::model::Accessor::Get),
        AstKind::ObjectMethodProperty(m) if m.kind == ObjectMethodKind::Set => Some(crate::model::Accessor::Set),
        _ => None,
    };
    b.declare_locals(kind);
    b.current = b.new_block();
    let (params, body, expression) = match kind {
        AstKind::Function(f) => (&f.params, f.body.as_deref(), None),
        AstKind::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(body) => (&f.params, Some(&**body), None),
            body => (&f.params, None, body.as_expression()),
        },
        _ => unreachable!("only function-like nodes are functions"),
    };
    b.rest = params.rest.is_some();
    b.lower_params(params);
    if let Some(body) = body {
        b.statements(&body.statements);
        let end = Span { start: body.span.end, end: body.span.end, ..b.span(body.span.end, body.span.end) };
        b.terminate(Term::Return(None), end);
    } else if let Some(expression) = expression {
        let value = b.expr(expression);
        let span = b.span(expression.span().start, expression.span().end);
        b.terminate(Term::Return(Some(value)), span);
    }
    b.finish()
}

struct Building {
    ops: Vec<(Op, Span)>,
    term: Option<(Term, Span)>,
    unwind: Option<BlockId>,
}

/// Where `break` and `continue` go from inside a loop, `switch` or labeled statement.
struct Jump<'a> {
    label: Option<&'a str>,
    /// A loop or `switch`: an unlabeled `break` leaves it.
    breakable: bool,
    break_to: BlockId,
    continue_to: Option<BlockId>,
    /// How many `finally` blocks were open when it started.
    finallys: usize,
}

#[derive(Clone, Copy)]
struct Finally<'a> {
    body: &'a BlockStatement<'a>,
    /// The handler outside the `try`, where a throw inside the `finally` goes.
    unwind: Option<BlockId>,
}

struct Builder<'b, 's, 'a> {
    cx: &'b Cx<'s, 'a>,
    file: &'b File<'b>,
    index: usize,
    /// This function's calls in `Function::calls`, by span.
    calls: HashMap<(u32, u32), u32>,
    atoms: &'b mut Atoms,
    regexes: &'b mut Vec<RegexLiteral>,
    locals: Vec<LocalInfo>,
    blocks: Vec<Building>,
    current: BlockId,
    unwind: Option<BlockId>,
    jumps: Vec<Jump<'a>>,
    finallys: Vec<Finally<'a>>,
    /// The label written on the statement being lowered, for the loop or block it names.
    label: Option<&'a str>,
    opaque: bool,
    ops: usize,
    handlers: Vec<(BlockId, Span)>,
    array_lengths: std::collections::BTreeMap<Local, usize>,
    export_bindings: std::collections::BTreeMap<String, u32>,
    rest: bool,
    accessor: Option<crate::model::Accessor>,
}

impl<'b, 's, 'a> Builder<'b, 's, 'a> {
    fn span(&self, start: u32, end: u32) -> Span {
        self.cx.span(start, end)
    }

    fn at(&self, span: oxc_span::Span) -> Span {
        self.cx.span(span.start, span.end)
    }

    fn atom(&mut self, text: &str) -> Atom {
        self.atoms.intern(text)
    }

    /// Parameters, `this`, then each variable the function declares, by its local.
    fn declare_locals(&mut self, kind: AstKind<'a>) {
        let scoping = self.cx.semantic.scoping();
        let nodes = self.cx.semantic.nodes();
        let params = params_of(kind).expect("a function has parameters");
        let count = params.items.len() + usize::from(params.rest.is_some());
        let unnamed = |span: Span| LocalInfo { name: None, span, tag: TyTag::Unknown, captured: false };
        for param in &params.items {
            let tag = param.type_annotation.as_ref().map_or(TyTag::Unknown, |t| tag_of_type(&t.type_annotation));
            self.locals.push(LocalInfo { tag, ..unnamed(self.at(param.span)) });
        }
        if let Some(rest) = &params.rest {
            self.locals.push(LocalInfo { tag: TyTag::Array, ..unnamed(self.at(rest.span)) });
        }
        let this = LocalInfo { name: Some(self.atom("this")), ..unnamed(self.at(kind.span())) };
        self.locals.push(this);
        let vars = &self.file.vars[self.index];
        let mut own: Vec<(&SymbolId, &u32)> = vars.iter().collect();
        own.sort_by_key(|(_, local)| **local);
        for (symbol, local) in own {
            let declaration = scoping.symbol_declaration(*symbol);
            let captured = scoping
                .get_resolved_reference_ids(*symbol)
                .iter()
                .any(|r| self.file.owners.of(scoping.get_reference(*r).node_id()) != Some(self.index));
            let info = LocalInfo {
                name: Some(self.atom(scoping.symbol_name(*symbol))),
                span: self.at(nodes.kind(declaration).span()),
                tag: declared_tag(nodes.kind(declaration), scoping.symbol_flags(*symbol).is_const_variable()),
                captured,
            };
            let local = *local as usize;
            if local < count {
                let tag = self.locals[local].tag;
                self.locals[local] = LocalInfo { tag, ..info };
            } else {
                while self.locals.len() <= local {
                    self.locals.push(unnamed(Span::default()));
                }
                self.locals[local] = info;
            }
        }
    }

    fn temp(&mut self, tag: TyTag) -> Local {
        self.locals.push(LocalInfo { name: None, span: Span::default(), tag, captured: false });
        (self.locals.len() - 1) as Local
    }

    fn new_block(&mut self) -> BlockId {
        self.blocks.push(Building { ops: Vec::new(), term: None, unwind: self.unwind });
        (self.blocks.len() - 1) as BlockId
    }

    fn emit(&mut self, op: Op, span: Span) {
        self.ops += 1;
        self.blocks[self.current as usize].ops.push((op, span));
    }

    /// A statement that lowered to no op since `emitted` (`x = x`, `const {} = y`, `x;`) still reads
    /// `value`: a copy into an unread temporary keeps the read, and the statement, in the body.
    fn keep_read(&mut self, emitted: usize, value: Local, span: Span) {
        if self.ops == emitted {
            let to = self.temp(TyTag::Unknown);
            self.emit(Op::Copy { to, from: value }, span);
        }
    }

    /// Ends the current block; what follows goes to a block nothing reaches until a jump does.
    fn terminate(&mut self, term: Term, span: Span) {
        let block = &mut self.blocks[self.current as usize];
        if block.term.is_none() {
            block.term = Some((term, span));
        }
        self.current = self.new_block();
    }

    fn goto(&mut self, to: BlockId, span: Span) {
        self.terminate(Term::Goto(to), span);
    }

    /// Ends the current block with a jump to `to` and continues there.
    fn enter(&mut self, to: BlockId, span: Span) {
        let block = &mut self.blocks[self.current as usize];
        if block.term.is_none() {
            block.term = Some((Term::Goto(to), span));
        }
        self.current = to;
    }

    fn set_unwind(&mut self, unwind: Option<BlockId>, span: Span) {
        self.unwind = unwind;
        let next = self.new_block();
        self.enter(next, span);
    }

    fn constant(&mut self, value: Const, span: Span) -> Local {
        let tag = match &value {
            Const::Undefined => TyTag::Undefined,
            Const::Null => TyTag::Null,
            Const::Bool(_) => TyTag::Bool,
            Const::Number(_) => TyTag::Number,
            Const::BigInt(_) => TyTag::BigInt,
            Const::String(_) => TyTag::String,
        };
        let to = self.temp(tag);
        self.emit(Op::Const { to, value }, span);
        to
    }

    fn finish(mut self) -> FlowBody {
        if self.blocks[self.current as usize].term.is_none() {
            self.blocks[self.current as usize].term = Some((Term::Unreachable, Span::default()));
        }
        let params = self.params();
        if self.opaque {
            let locals = self.locals.into_iter().take(usize::from(params) + 1).collect();
            return FlowBody { params, locals, opaque: true, ..FlowBody::default() };
        }
        // Sized exactly: a program holds every function's body at once.
        let count: usize = self.blocks.iter().map(|b| b.ops.len()).sum();
        let mut locals = self.locals;
        locals.shrink_to_fit();
        let mut body = FlowBody {
            params,
            rest: self.rest,
            accessor: self.accessor,
            handlers: self.handlers,
            array_lengths: self.array_lengths,
            export_bindings: self.export_bindings,
            locals,
            ops: Vec::with_capacity(count),
            spans: Vec::with_capacity(count),
            blocks: Vec::with_capacity(self.blocks.len()),
            ..FlowBody::default()
        };
        for building in self.blocks {
            let start = body.ops.len() as u32;
            for (op, span) in building.ops {
                body.ops.push(op);
                body.spans.push(span);
            }
            let (mut term, span) = building.term.unwrap_or((Term::Unreachable, Span::default()));
            if let Term::Branch { test: Test::Call(result), .. } = &mut term {
                let at =
                    (start..body.ops.len() as u32).rev().find(|i| matches!(body.ops[*i as usize], Op::Call { to, .. } if to == *result));
                *result = at.expect("a predicate branch follows its call in the same block");
            }
            body.blocks.push(Block { ops: start..body.ops.len() as u32, term, unwind: building.unwind, span });
        }
        body.order = order(&body);
        body
    }

    // Statements.

    fn statements(&mut self, statements: &'a [Statement<'a>]) {
        // Function declarations are hoisted to the start of their block.
        for statement in statements {
            let function = match statement {
                Statement::FunctionDeclaration(f) => Some(f),
                Statement::ExportDeclaration(d) => match &d.declaration {
                    oxc_ast::ast::Declaration::FunctionDeclaration(f) => Some(f),
                    _ => None,
                },
                _ => None,
            };
            if let Some(f) = function
                && f.body.is_some()
            {
                self.declare_function(f);
            }
        }
        for statement in statements {
            self.statement(statement);
        }
    }

    fn declare_function(&mut self, f: &'a oxc_ast::ast::Function<'a>) {
        let Some(function) = self.function_index(f.span) else { return };
        let to = self.temp(TyTag::Function);
        self.emit(Op::Closure { to, function }, self.at(f.span));
        if let Some(symbol) = f.id.as_ref().and_then(|id| id.symbol_id.get()) {
            self.write_symbol(symbol, &f.id.as_ref().expect("checked").name, to, self.at(f.span));
        }
    }

    fn function_index(&self, span: oxc_span::Span) -> Option<usize> {
        self.file.by_span.get(&(span.start, span.end)).copied()
    }

    fn statement(&mut self, statement: &'a Statement<'a>) {
        let label = self.label.take();
        let span = self.at(statement.span());
        match statement {
            Statement::BlockStatement(block) => self.labeled_block(label, |b| b.statements(&block.body), span),
            Statement::ExpressionStatement(s) => {
                let emitted = self.ops;
                let value = self.expr(&s.expression);
                self.keep_read(emitted, value, span);
            }
            Statement::VariableDeclaration(d) => self.variable_declaration(d),
            Statement::FunctionDeclaration(_) => {}
            Statement::ExportDeclaration(d) => match &d.declaration {
                oxc_ast::ast::Declaration::VariableDeclaration(v) => self.variable_declaration(v),
                oxc_ast::ast::Declaration::ClassDeclaration(c) => {
                    let value = self.class(c);
                    if let Some(id) = &c.id
                        && let Some(symbol) = id.symbol_id.get()
                    {
                        self.write_symbol(symbol, &id.name, value, span);
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(d) => {
                let value = match &d.declaration {
                    oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) => Some(self.closure(f.span, span)),
                    oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) => Some(self.class(c)),
                    other => other.as_expression().map(|e| self.expr(e)),
                };
                if let Some(from) = value {
                    let slot = Slot::Module(self.atom("default"));
                    self.emit(Op::StoreOuter { slot, from }, span);
                }
            }
            Statement::ClassDeclaration(class) => {
                let value = self.class(class);
                if let Some(id) = &class.id
                    && let Some(symbol) = id.symbol_id.get()
                {
                    self.write_symbol(symbol, &id.name, value, span);
                }
            }
            Statement::TSEnumDeclaration(e) if !e.declare => {
                let to = self.temp(TyTag::PlainObject);
                self.emit(Op::Alloc { to, kind: AllocKind::Object }, span);
                if let Some(symbol) = e.id.symbol_id.get() {
                    self.write_symbol(symbol, &e.id.name, to, span);
                }
            }
            Statement::IfStatement(s) => {
                let (then, otherwise, join) = (self.new_block(), self.new_block(), self.new_block());
                self.cond(&s.test, then, otherwise);
                self.current = then;
                self.labeled_block(label, |b| b.statement(&s.consequent), span);
                self.goto(join, span);
                self.current = otherwise;
                if let Some(alternate) = &s.alternate {
                    self.statement(alternate);
                }
                self.enter(join, span);
            }
            Statement::WhileStatement(s) => {
                let (head, body, exit) = (self.new_block(), self.new_block(), self.new_block());
                self.enter(head, span);
                self.cond(&s.test, body, exit);
                self.current = body;
                self.in_loop(label, exit, head, |b| b.statement(&s.body));
                self.goto(head, span);
                self.current = exit;
            }
            Statement::DoWhileStatement(s) => {
                let (body, test, exit) = (self.new_block(), self.new_block(), self.new_block());
                self.enter(body, span);
                self.in_loop(label, exit, test, |b| b.statement(&s.body));
                self.enter(test, span);
                self.cond(&s.test, body, exit);
                self.current = exit;
            }
            Statement::ForStatement(s) => {
                match &s.init {
                    Some(ForStatementInit::VariableDeclaration(d)) => self.variable_declaration(d),
                    Some(init) => _ = init.as_expression().map(|e| self.expr(e)),
                    None => {}
                }
                let (head, body, update, exit) = (self.new_block(), self.new_block(), self.new_block(), self.new_block());
                self.enter(head, span);
                match &s.test {
                    Some(test) => self.cond(test, body, exit),
                    None => self.goto(body, span),
                }
                self.current = body;
                self.in_loop(label, exit, update, |b| b.statement(&s.body));
                self.enter(update, span);
                if let Some(e) = &s.update {
                    self.expr(e);
                }
                self.goto(head, span);
                self.current = exit;
            }
            Statement::ForInStatement(s) => self.for_each(label, &s.left, &s.right, &s.body, true, false, span),
            Statement::ForOfStatement(s) => self.for_each(label, &s.left, &s.right, &s.body, false, s.r#await, span),
            Statement::LabeledStatement(s) => {
                self.label = Some(s.label.name.as_str());
                self.statement(&s.body);
                self.label = None;
            }
            Statement::BreakStatement(s) => self.jump(s.label.as_ref().map(|l| l.name.as_str()), false, span),
            Statement::ContinueStatement(s) => self.jump(s.label.as_ref().map(|l| l.name.as_str()), true, span),
            Statement::ReturnStatement(s) => {
                let value = s.argument.as_ref().map(|e| self.expr(e));
                self.run_finallys(0, span);
                self.terminate(Term::Return(value), span);
            }
            Statement::ThrowStatement(s) => {
                let value = self.expr(&s.argument);
                self.terminate(Term::Throw(value), span);
            }
            Statement::TryStatement(s) => self.try_statement(s, label, span),
            Statement::SwitchStatement(s) => self.switch(s, label, span),
            Statement::WithStatement(s) => {
                self.opaque = true;
                self.expr(&s.object);
                self.statement(&s.body);
            }
            Statement::EmptyStatement(_) | Statement::DebuggerStatement(_) => {}
            // Types, `declare`, and module declarations, which a function body cannot hold.
            _ => {}
        }
    }

    /// A block a label names: `break label` leaves it.
    fn labeled_block(&mut self, label: Option<&'a str>, lower: impl FnOnce(&mut Self), span: Span) {
        let Some(label) = label else { return lower(self) };
        let exit = self.new_block();
        self.jumps.push(Jump { label: Some(label), breakable: false, break_to: exit, continue_to: None, finallys: self.finallys.len() });
        lower(self);
        self.jumps.pop();
        self.enter(exit, span);
    }

    fn in_loop(&mut self, label: Option<&'a str>, exit: BlockId, next: BlockId, lower: impl FnOnce(&mut Self)) {
        self.jumps.push(Jump { label, breakable: true, break_to: exit, continue_to: Some(next), finallys: self.finallys.len() });
        lower(self);
        self.jumps.pop();
    }

    #[allow(clippy::too_many_arguments, reason = "the two loop forms differ in two flags")]
    fn for_each(
        &mut self,
        label: Option<&'a str>,
        left: &'a ForStatementLeft<'a>,
        right: &'a Expression<'a>,
        body: &'a Statement<'a>,
        keys: bool,
        awaits: bool,
        span: Span,
    ) {
        let of = self.expr(right);
        let (head, entry, exit) = (self.new_block(), self.new_block(), self.new_block());
        self.enter(head, span);
        self.terminate(Term::Branch { on: of, test: Test::More, then: entry, otherwise: exit }, span);
        self.current = entry;
        let tag = if keys { TyTag::String } else { TyTag::Unknown };
        let mut element = self.temp(tag);
        self.emit(Op::Iterate { to: element, of, keys }, span);
        if awaits {
            let awaited = self.temp(TyTag::Unknown);
            self.emit(Op::Await { to: awaited, of: element }, span);
            element = awaited;
        }
        match left {
            ForStatementLeft::VariableDeclaration(d) => {
                if let Some(declarator) = d.declarations.first() {
                    self.bind(&declarator.id, element);
                }
            }
            target => {
                if let Some(target) = target.as_assignment_target() {
                    self.assign_target(target, element, span);
                }
            }
        }
        self.in_loop(label, exit, head, |b| b.statement(body));
        self.goto(head, span);
        self.current = exit;
    }

    fn jump(&mut self, label: Option<&str>, continues: bool, span: Span) {
        let target = self.jumps.iter().rposition(|j| match label {
            Some(label) => j.label == Some(label),
            None if continues => j.continue_to.is_some(),
            None => j.breakable,
        });
        let Some(target) = target else {
            self.terminate(Term::Unreachable, span);
            return;
        };
        let jump = &self.jumps[target];
        let (to, finallys) = (if continues { jump.continue_to } else { Some(jump.break_to) }, jump.finallys);
        self.run_finallys(finallys, span);
        match to {
            Some(to) => self.goto(to, span),
            None => self.terminate(Term::Unreachable, span),
        }
    }

    /// Lowers a copy of each open `finally` above `depth`, innermost first, on the path that leaves them.
    fn run_finallys(&mut self, depth: usize, span: Span) {
        if self.finallys.len() <= depth {
            return;
        }
        let (unwind, open) = (self.unwind, self.finallys.clone());
        for i in (depth..open.len()).rev() {
            self.finallys.truncate(i);
            self.set_unwind(open[i].unwind, span);
            self.statements(&open[i].body.body);
        }
        self.finallys = open;
        self.set_unwind(unwind, span);
    }

    fn try_statement(&mut self, s: &'a TryStatement<'a>, label: Option<&'a str>, span: Span) {
        let outer = self.unwind;
        let join = self.new_block();
        // The copy of the `finally` that a throw enters: it runs the block and throws again.
        let rethrow = s.finalizer.as_ref().map(|_| {
            self.unwind = outer;
            self.new_block()
        });
        let handler = s.handler.as_ref().map(|_| {
            self.unwind = rethrow.or(outer);
            self.new_block()
        });
        let labeled = label.map(|label| {
            self.jumps.push(Jump {
                label: Some(label),
                breakable: false,
                break_to: join,
                continue_to: None,
                finallys: self.finallys.len(),
            });
        });
        if let Some(finalizer) = &s.finalizer {
            self.finallys.push(Finally { body: finalizer, unwind: outer });
        }
        if let Some(handler) = handler {
            self.handlers.push((handler, span));
        }
        self.set_unwind(handler.or(rethrow).or(outer), span);
        self.statements(&s.block.body);
        self.complete_try(s, outer, join, span);
        if let (Some(clause), Some(handler)) = (&s.handler, handler) {
            self.current = handler;
            self.unwind = rethrow.or(outer);
            let caught = self.temp(TyTag::Unknown);
            self.emit(Op::Catch { to: caught }, self.at(clause.span));
            if let Some(param) = &clause.param {
                self.bind(&param.pattern, caught);
            }
            self.statements(&clause.body.body);
            self.complete_try(s, outer, join, span);
        }
        if s.finalizer.is_some() {
            self.finallys.pop();
        }
        if let (Some(finalizer), Some(rethrow)) = (&s.finalizer, rethrow) {
            self.current = rethrow;
            self.unwind = outer;
            let thrown = self.temp(TyTag::Unknown);
            self.emit(Op::Catch { to: thrown }, self.at(finalizer.span));
            self.statements(&finalizer.body);
            self.terminate(Term::Throw(thrown), self.at(finalizer.span));
        }
        if labeled.is_some() {
            self.jumps.pop();
        }
        self.unwind = outer;
        self.current = join;
    }

    /// The normal end of a `try` block or its handler: the `finally`, then on.
    fn complete_try(&mut self, s: &'a TryStatement<'a>, outer: Option<BlockId>, join: BlockId, span: Span) {
        if let Some(finalizer) = &s.finalizer {
            let open = self.finallys.pop();
            self.set_unwind(outer, span);
            self.statements(&finalizer.body);
            self.finallys.extend(open);
        }
        self.goto(join, span);
    }

    fn switch(&mut self, s: &'a SwitchStatement<'a>, label: Option<&'a str>, span: Span) {
        let on = self.expr(&s.discriminant);
        let exit = self.new_block();
        let bodies: Vec<BlockId> = s.cases.iter().map(|_| self.new_block()).collect();
        for case in &s.cases {
            for statement in &case.consequent {
                if let Statement::FunctionDeclaration(f) = statement
                    && f.body.is_some()
                {
                    self.declare_function(f);
                }
            }
        }
        let mut default = None;
        for (case, body) in s.cases.iter().zip(&bodies) {
            let Some(test) = &case.test else {
                default = Some(*body);
                continue;
            };
            let other = self.expr(test);
            let next = self.new_block();
            let test_span = self.at(test.span());
            self.terminate(Term::Branch { on, test: Test::Eq { other, strict: true }, then: *body, otherwise: next }, test_span);
            self.current = next;
        }
        self.goto(default.unwrap_or(exit), span);
        self.jumps.push(Jump { label, breakable: true, break_to: exit, continue_to: None, finallys: self.finallys.len() });
        for (i, (case, body)) in s.cases.iter().zip(&bodies).enumerate() {
            self.current = *body;
            for statement in &case.consequent {
                if !matches!(statement, Statement::FunctionDeclaration(_)) {
                    self.statement(statement);
                }
            }
            self.goto(bodies.get(i + 1).copied().unwrap_or(exit), span);
        }
        self.jumps.pop();
        self.current = exit;
    }

    fn variable_declaration(&mut self, d: &'a VariableDeclaration<'a>) {
        if d.declare {
            return;
        }
        for declarator in &d.declarations {
            let span = self.at(declarator.span);
            match &declarator.init {
                Some(init) => {
                    let emitted = self.ops;
                    let value = self.expr(init);
                    self.bind(&declarator.id, value);
                    self.keep_read(emitted, value, span);
                }
                None if d.kind != VariableDeclarationKind::Var => {
                    let value = self.constant(Const::Undefined, span);
                    self.bind(&declarator.id, value);
                }
                None => {}
            }
        }
    }

    // Bindings and assignments.

    fn lower_params(&mut self, params: &'a FormalParameters<'a>) {
        for (i, param) in params.items.iter().enumerate() {
            let span = self.at(param.span);
            let mut value = i as Local;
            if let Some(default) = &param.initializer {
                value = self.default(value, default, span);
            }
            match &param.pattern {
                BindingPattern::BindingIdentifier(id) if id.symbol_id.get().and_then(|s| self.own(s)) == Some(i as Local) => {
                    if value != i as Local {
                        self.emit(Op::Copy { to: i as Local, from: value }, span);
                    }
                }
                pattern => self.bind(pattern, value),
            }
        }
        if let Some(rest) = &params.rest {
            let local = params.items.len() as Local;
            match &rest.rest.argument {
                BindingPattern::BindingIdentifier(id) if id.symbol_id.get().and_then(|s| self.own(s)) == Some(local) => {}
                pattern => self.bind(pattern, local),
            }
        }
    }

    /// `value === undefined ? default : value`.
    fn default(&mut self, value: Local, default: &'a Expression<'a>, span: Span) -> Local {
        let merged = self.temp(TyTag::Unknown);
        self.emit(Op::Copy { to: merged, from: value }, span);
        let (fill, join) = (self.new_block(), self.new_block());
        self.terminate(Term::Branch { on: value, test: Test::Undefined, then: fill, otherwise: join }, span);
        self.current = fill;
        let filled = self.expr(default);
        self.emit(Op::Copy { to: merged, from: filled }, span);
        self.enter(join, span);
        merged
    }

    fn bind(&mut self, pattern: &'a BindingPattern<'a>, value: Local) {
        match pattern {
            BindingPattern::BindingIdentifier(id) => {
                if let Some(symbol) = id.symbol_id.get() {
                    self.write_symbol(symbol, &id.name, value, self.at(id.span));
                }
            }
            BindingPattern::AssignmentPattern(p) => {
                let value = self.default(value, &p.right, self.at(p.span));
                self.bind(&p.left, value);
            }
            BindingPattern::ObjectPattern(p) => {
                for property in &p.properties {
                    let key = self.property_key(&property.key);
                    let element = self.temp(TyTag::Unknown);
                    self.emit(Op::Load { to: element, base: value, key }, self.at(property.span));
                    self.bind(&property.value, element);
                }
                if let Some(rest) = &p.rest {
                    let copy = self.temp(TyTag::PlainObject);
                    self.emit(Op::Alloc { to: copy, kind: AllocKind::Object }, self.at(rest.span));
                    self.emit(Op::Spread { to: copy, from: value, shallow: true }, self.at(rest.span));
                    self.bind(&rest.argument, copy);
                }
            }
            BindingPattern::ArrayPattern(p) => {
                for (i, element) in p.elements.iter().enumerate() {
                    let Some(element) = element.as_binding_pattern() else { continue };
                    let loaded = self.temp(TyTag::Unknown);
                    self.emit(Op::Load { to: loaded, base: value, key: Key::Index(i as u32) }, self.at(element.span()));
                    self.bind(element, loaded);
                }
                if let Some(rest) = &p.rest {
                    let copy = self.temp(TyTag::Array);
                    self.emit(Op::Alloc { to: copy, kind: AllocKind::Array }, self.at(rest.span));
                    self.emit(Op::Spread { to: copy, from: value, shallow: false }, self.at(rest.span));
                    self.bind(&rest.argument, copy);
                }
            }
        }
    }

    fn assign_target(&mut self, target: &'a AssignmentTarget<'a>, value: Local, span: Span) {
        match target {
            AssignmentTarget::ArrayAssignmentTarget(t) => {
                for (i, element) in t.elements.iter().enumerate() {
                    if matches!(element, ArrayAssignmentTargetElement::Elision(_)) {
                        continue;
                    }
                    let loaded = self.temp(TyTag::Unknown);
                    self.emit(Op::Load { to: loaded, base: value, key: Key::Index(i as u32) }, self.at(element.span()));
                    self.assign_maybe_default(element_target(element), loaded, span);
                }
                if let Some(rest) = &t.rest {
                    let copy = self.temp(TyTag::Array);
                    self.emit(Op::Alloc { to: copy, kind: AllocKind::Array }, self.at(rest.span));
                    self.emit(Op::Spread { to: copy, from: value, shallow: false }, self.at(rest.span));
                    self.assign_target(&rest.target, copy, span);
                }
            }
            AssignmentTarget::ObjectAssignmentTarget(t) => {
                for property in &t.properties {
                    match property {
                        AssignmentTargetProperty::AssignmentTargetPropertyIdentifier(p) => {
                            let key = Key::Static(self.atom(&p.binding.name));
                            let mut loaded = self.temp(TyTag::Unknown);
                            self.emit(Op::Load { to: loaded, base: value, key }, self.at(p.span));
                            if let Some(init) = &p.init {
                                loaded = self.default(loaded, init, self.at(p.span));
                            }
                            self.write_reference(&p.binding, loaded, self.at(p.span));
                        }
                        AssignmentTargetProperty::AssignmentTargetPropertyProperty(p) => {
                            let key = self.property_key(&p.name);
                            let loaded = self.temp(TyTag::Unknown);
                            self.emit(Op::Load { to: loaded, base: value, key }, self.at(p.span));
                            self.assign_maybe_default(&p.binding, loaded, span);
                        }
                    }
                }
                if let Some(rest) = &t.rest {
                    let copy = self.temp(TyTag::PlainObject);
                    self.emit(Op::Alloc { to: copy, kind: AllocKind::Object }, self.at(rest.span));
                    self.emit(Op::Spread { to: copy, from: value, shallow: true }, self.at(rest.span));
                    self.assign_target(&rest.target, copy, span);
                }
            }
            target => {
                if let Some(simple) = target.as_simple_assignment_target() {
                    self.assign_simple(simple, value, span);
                }
            }
        }
    }

    fn assign_maybe_default(&mut self, target: &'a AssignmentTargetMaybeDefault<'a>, value: Local, span: Span) {
        match target {
            AssignmentTargetMaybeDefault::AssignmentTargetWithDefault(t) => {
                let value = self.default(value, &t.init, self.at(t.span));
                self.assign_target(&t.binding, value, span);
            }
            target => {
                if let Some(target) = target.as_assignment_target() {
                    self.assign_target(target, value, span);
                }
            }
        }
    }

    fn assign_simple(&mut self, target: &'a SimpleAssignmentTarget<'a>, value: Local, span: Span) {
        match target {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => self.write_reference(id, value, span),
            SimpleAssignmentTarget::TSAsExpression(e) => self.assign_expression(&e.expression, value, span),
            SimpleAssignmentTarget::TSSatisfiesExpression(e) => self.assign_expression(&e.expression, value, span),
            SimpleAssignmentTarget::TSNonNullExpression(e) => self.assign_expression(&e.expression, value, span),
            SimpleAssignmentTarget::TSTypeAssertion(e) => self.assign_expression(&e.expression, value, span),
            target => {
                if let Some(member) = target.as_member_expression() {
                    let (base, key) = self.member_place(member);
                    self.emit(Op::Store { base, key, from: value }, span);
                }
            }
        }
    }

    /// An assignment through a type wrapper: `(x as T) = v`, `x! = v`.
    fn assign_expression(&mut self, e: &'a Expression<'a>, value: Local, span: Span) {
        match e.without_parentheses() {
            Expression::Identifier(id) => self.write_reference(id, value, span),
            e => {
                if let Some(member) = e.as_member_expression() {
                    let (base, key) = self.member_place(member);
                    self.emit(Op::Store { base, key, from: value }, span);
                }
            }
        }
    }

    fn member_place(&mut self, member: &'a MemberExpression<'a>) -> (Local, Key) {
        let base = self.expr(member.object());
        let key = match member {
            MemberExpression::StaticMemberExpression(m) => Key::Static(self.atom(&m.property.name)),
            MemberExpression::PrivateFieldExpression(m) => Key::Static(self.atom(&format!("#{}", m.field.name))),
            MemberExpression::ComputedMemberExpression(m) => self.computed_key(&m.expression),
        };
        (base, key)
    }

    fn computed_key(&mut self, e: &'a Expression<'a>) -> Key {
        match e.without_parentheses() {
            Expression::StringLiteral(s) => Key::Static(self.atom(&js(s))),
            Expression::NumericLiteral(n) if n.value >= 0.0 && n.value.fract() == 0.0 && n.value < f64::from(u32::MAX) => {
                Key::Index(n.value as u32)
            }
            e => Key::Dynamic(self.expr(e)),
        }
    }

    fn property_key(&mut self, key: &'a PropertyKey<'a>) -> Key {
        match key {
            PropertyKey::StaticIdentifier(id) => Key::Static(self.atom(&id.name)),
            PropertyKey::PrivateIdentifier(id) => Key::Static(self.atom(&format!("#{}", id.name))),
            PropertyKey::StaticStringLiteral(s) => Key::Static(self.atom(&js(s))),
            PropertyKey::StaticNumericLiteral(n) => self.computed_key_number(n.value),
            key => match key.as_expression() {
                Some(e) => self.computed_key(e),
                None => Key::Static(self.atom("")),
            },
        }
    }

    fn computed_key_number(&mut self, value: f64) -> Key {
        if value >= 0.0 && value.fract() == 0.0 && value < f64::from(u32::MAX) {
            Key::Index(value as u32)
        } else {
            Key::Static(self.atom(&value.to_string()))
        }
    }

    /// This function's own local for a symbol.
    fn own(&self, symbol: SymbolId) -> Option<Local> {
        self.file.vars.get(self.index)?.get(&symbol).copied()
    }

    /// Where a symbol of another scope lives.
    fn outer_slot(&mut self, symbol: SymbolId, name: &str) -> Slot {
        let scoping = self.cx.semantic.scoping();
        if let Some(function) = self.file.owners.of(scoping.symbol_declaration(symbol))
            && let Some(local) = self.file.vars[function].get(&symbol)
        {
            return Slot::Captured { function, local: *local };
        }
        if let Some((import, imported)) = self.file.bindings.get(&symbol) {
            let name = self.atom(imported);
            return Slot::Import { import: *import, name };
        }
        Slot::Module(self.atom(name))
    }

    fn write_symbol(&mut self, symbol: SymbolId, name: &str, value: Local, span: Span) {
        match self.own(symbol) {
            Some(local) if local == value => {}
            Some(local) => self.emit(Op::Copy { to: local, from: value }, span),
            None => {
                let slot = self.outer_slot(symbol, name);
                if self.index == self.file.functions.len()
                    && let Slot::Module(binding) = slot
                {
                    for exported in self.cx.index().exported(symbol) {
                        self.export_bindings.insert(exported.clone(), binding);
                    }
                }
                self.emit(Op::StoreOuter { slot, from: value }, span);
            }
        }
    }

    fn write_reference(&mut self, id: &'a IdentifierReference<'a>, value: Local, span: Span) {
        match symbol(self.cx, id) {
            Some(symbol) => self.write_symbol(symbol, &id.name, value, span),
            None => {
                let slot = Slot::Global(self.atom(&id.name));
                self.emit(Op::StoreOuter { slot, from: value }, span);
            }
        }
    }

    fn read_reference(&mut self, id: &'a IdentifierReference<'a>) -> Local {
        let span = self.at(id.span);
        match symbol(self.cx, id) {
            Some(symbol) => match self.own(symbol) {
                Some(local) => local,
                None => {
                    let slot = self.outer_slot(symbol, &id.name);
                    let to = self.temp(TyTag::Unknown);
                    self.emit(Op::LoadOuter { to, slot }, span);
                    to
                }
            },
            None => match id.name.as_str() {
                "undefined" => self.constant(Const::Undefined, span),
                "NaN" => self.constant(Const::Number(f64::NAN), span),
                "Infinity" => self.constant(Const::Number(f64::INFINITY), span),
                name => {
                    let slot = Slot::Global(self.atom(name));
                    let to = self.temp(TyTag::Unknown);
                    self.emit(Op::LoadOuter { to, slot }, span);
                    to
                }
            },
        }
    }

    fn this(&mut self, span: Span) -> Local {
        // An arrow function's `this` is its enclosing function's.
        let mut function = self.index;
        loop {
            let Some(&node) = self.file.owners.nodes.get(function) else {
                return self.constant(Const::Undefined, span);
            };
            if !matches!(self.cx.semantic.nodes().kind(node), AstKind::ArrowFunctionExpression(_)) {
                break;
            }
            match self.file.owners.of(node) {
                Some(parent) => function = parent,
                None => {
                    let slot = Slot::Global(self.atom("this"));
                    let to = self.temp(TyTag::Unknown);
                    self.emit(Op::LoadOuter { to, slot }, span);
                    return to;
                }
            }
        }
        if function == self.index {
            return Local::from(self.params());
        }
        let params = params_of(self.cx.semantic.nodes().kind(self.file.owners.nodes[function]))
            .map_or(0, |p| p.items.len() + usize::from(p.rest.is_some()));
        let to = self.temp(TyTag::Unknown);
        self.emit(Op::LoadOuter { to, slot: Slot::Captured { function, local: params as Local } }, span);
        to
    }

    fn params(&self) -> u16 {
        self.file
            .owners
            .nodes
            .get(self.index)
            .and_then(|node| params_of(self.cx.semantic.nodes().kind(*node)))
            .map_or(0, |p| p.items.len() + usize::from(p.rest.is_some())) as u16
    }

    // Conditions.

    /// Branches to `then` when `e` is truthy, to `otherwise` when not, with the test a domain narrows on.
    fn cond(&mut self, e: &'a Expression<'a>, then: BlockId, otherwise: BlockId) {
        let span = self.at(e.span());
        match e {
            Expression::ParenthesizedExpression(p) => self.cond(&p.expression, then, otherwise),
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => self.cond(&u.argument, otherwise, then),
            Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
                let middle = self.new_block();
                self.cond(&l.left, middle, otherwise);
                self.current = middle;
                self.cond(&l.right, then, otherwise);
            }
            Expression::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
                let middle = self.new_block();
                self.cond(&l.left, then, middle);
                self.current = middle;
                self.cond(&l.right, then, otherwise);
            }
            Expression::BinaryExpression(b) => {
                let negated = matches!(b.operator, BinaryOperator::Inequality | BinaryOperator::StrictInequality);
                let (yes, no) = if negated { (otherwise, then) } else { (then, otherwise) };
                if let Some((on, test)) = self.nullish_test(b) {
                    self.terminate(Term::Branch { on, test, then: yes, otherwise: no }, span);
                    return;
                }
                let strict = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::StrictInequality);
                let test = match b.operator {
                    BinaryOperator::Equality
                    | BinaryOperator::Inequality
                    | BinaryOperator::StrictEquality
                    | BinaryOperator::StrictInequality => {
                        let (on, other) = (self.expr(&b.left), self.expr(&b.right));
                        Some((on, Test::Eq { other, strict }))
                    }
                    BinaryOperator::LessThan => self.compare(b, Cmp::Lt),
                    BinaryOperator::LessEqualThan => self.compare(b, Cmp::Le),
                    BinaryOperator::GreaterThan => self.compare(b, Cmp::Gt),
                    BinaryOperator::GreaterEqualThan => self.compare(b, Cmp::Ge),
                    BinaryOperator::Instanceof => {
                        let (on, class) = (self.expr(&b.left), self.expr(&b.right));
                        Some((on, Test::InstanceOf(class)))
                    }
                    BinaryOperator::In => {
                        let (key, on) = (self.expr(&b.left), self.expr(&b.right));
                        Some((on, Test::In { key }))
                    }
                    _ => None,
                };
                match test {
                    Some((on, test)) => self.terminate(Term::Branch { on, test, then: yes, otherwise: no }, span),
                    None => {
                        let on = self.expr(e);
                        self.terminate(Term::Branch { on, test: Test::Truthy, then, otherwise }, span);
                    }
                }
            }
            Expression::CallExpression(call)
                if matches!(call.arguments.first().and_then(Argument::as_expression), Some(Expression::Identifier(_))) =>
            {
                let result = self.expr(e);
                let called =
                    self.blocks[self.current as usize].ops.iter().any(|(op, _)| matches!(op, Op::Call { to, .. } if *to == result));
                let on = match call.arguments.first().and_then(Argument::as_expression) {
                    Some(Expression::Identifier(id)) if called => symbol(self.cx, id).and_then(|s| self.own(s)),
                    _ => None,
                };
                match on {
                    // `finish` replaces the call's result with the call's op index.
                    Some(on) => self.terminate(Term::Branch { on, test: Test::Call(result), then, otherwise }, span),
                    None => self.terminate(Term::Branch { on: result, test: Test::Truthy, then, otherwise }, span),
                }
            }
            e => {
                let on = self.expr(e);
                self.terminate(Term::Branch { on, test: Test::Truthy, then, otherwise }, span);
            }
        }
    }

    fn compare(&mut self, b: &'a oxc_ast::ast::BinaryExpression<'a>, cmp: Cmp) -> Option<(Local, Test)> {
        let (on, other) = (self.expr(&b.left), self.expr(&b.right));
        Some((on, Test::Compare(cmp, other)))
    }

    /// `x == null`, `x === undefined`, `typeof x === 'object'` and their mirrors: the operand and its test.
    fn nullish_test(&mut self, b: &'a oxc_ast::ast::BinaryExpression<'a>) -> Option<(Local, Test)> {
        let strict = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::StrictInequality);
        let equality = strict || matches!(b.operator, BinaryOperator::Equality | BinaryOperator::Inequality);
        if !equality {
            return None;
        }
        let nothing = |e: &Expression| match e.without_parentheses() {
            Expression::NullLiteral(_) => Some(Test::Null),
            Expression::Identifier(id) if id.name == "undefined" => Some(Test::Undefined),
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => Some(Test::Undefined),
            _ => None,
        };
        let typeof_of = |e: &'a Expression<'a>| match e.without_parentheses() {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof => Some(&u.argument),
            _ => None,
        };
        let string = |e: &'a Expression<'a>| match e.without_parentheses() {
            Expression::StringLiteral(s) => s.value.as_str(),
            _ => None,
        };
        if let Some(test) = nothing(&b.right).or_else(|| nothing(&b.left)) {
            let operand = if nothing(&b.right).is_some() { &b.left } else { &b.right };
            let on = self.expr(operand);
            return Some((on, if strict { test } else { Test::Nullish }));
        }
        let (operand, text) = match (typeof_of(&b.left), string(&b.right), typeof_of(&b.right), string(&b.left)) {
            (Some(operand), Some(text), ..) | (_, _, Some(operand), Some(text)) => (operand, text),
            _ => return None,
        };
        let on = self.expr(operand);
        let test = if text == "undefined" { Test::Undefined } else { Test::TypeOf(self.atom(text)) };
        Some((on, test))
    }

    // Expressions.

    fn expr(&mut self, e: &'a Expression<'a>) -> Local {
        let span = self.at(e.span());
        match e {
            Expression::BooleanLiteral(b) => self.constant(Const::Bool(b.value), span),
            Expression::NullLiteral(_) => self.constant(Const::Null, span),
            Expression::NumericLiteral(n) => self.constant(Const::Number(n.value), span),
            Expression::BigIntLiteral(n) => {
                let atom = self.atom(n.raw.as_ref().map_or("", |r| r.as_str()));
                self.constant(Const::BigInt(atom), span)
            }
            Expression::StringLiteral(s) => {
                let atom = self.atom(&js(s));
                self.constant(Const::String(atom), span)
            }
            Expression::RegExpLiteral(r) => {
                let index = self.regexes.len() as u32;
                let (pattern, flags) = (r.regex.pattern.text.to_string(), r.regex.flags.to_string());
                self.regexes.push(RegexLiteral { pattern, flags, module: None });
                let to = self.temp(TyTag::Regex);
                self.emit(Op::Alloc { to, kind: AllocKind::Regex(index) }, span);
                to
            }
            Expression::TemplateLiteral(t) => self.template(t, span),
            Expression::Identifier(id) => self.read_reference(id),
            Expression::Super(_) => {
                let to = self.temp(TyTag::Unknown);
                let slot = Slot::Global(self.atom("super"));
                self.emit(Op::LoadOuter { to, slot }, span);
                to
            }
            Expression::ThisExpression(_) => self.this(span),
            Expression::ArrayExpression(a) => {
                let to = self.temp(TyTag::Array);
                self.emit(Op::Alloc { to, kind: AllocKind::Array }, span);
                if !a.elements.iter().any(|e| matches!(e, ArrayExpressionElement::SpreadElement(_))) {
                    self.array_lengths.insert(to, a.elements.len());
                }
                for (i, element) in a.elements.iter().enumerate() {
                    match element {
                        ArrayExpressionElement::SpreadElement(s) => {
                            let from = self.expr(&s.argument);
                            self.emit(Op::Spread { to, from, shallow: false }, self.at(s.span));
                        }
                        ArrayExpressionElement::Elision(_) => {}
                        element => {
                            let Some(element) = element.as_expression() else { continue };
                            let from = self.expr(element);
                            self.emit(Op::Store { base: to, key: Key::Index(i as u32), from }, self.at(element.span()));
                        }
                    }
                }
                to
            }
            Expression::ObjectExpression(o) => {
                let to = self.temp(TyTag::PlainObject);
                self.emit(Op::Alloc { to, kind: AllocKind::Object }, span);
                for property in &o.properties {
                    match property {
                        ObjectPropertyKind::ObjectProperty(p) => {
                            let key = self.property_key(&p.key);
                            let from = self.expr(&p.value);
                            self.emit(Op::Store { base: to, key, from }, self.at(p.span));
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            let key = self.property_key(&m.key);
                            let from = self.closure(m.value.span, self.at(m.span));
                            self.emit(Op::Store { base: to, key, from }, self.at(m.span));
                        }
                        ObjectPropertyKind::SpreadProperty(s) => {
                            let from = self.expr(&s.argument);
                            self.emit(Op::Spread { to, from, shallow: true }, self.at(s.span));
                        }
                    }
                }
                to
            }
            Expression::ArrowFunctionExpression(f) => self.closure(f.span, span),
            Expression::FunctionExpression(f) => self.closure(f.span, span),
            Expression::ClassExpression(c) => self.class(c),
            Expression::AssignmentExpression(a) => self.assignment(a, span),
            Expression::AwaitExpression(a) => {
                let of = self.expr(&a.argument);
                let to = self.temp(TyTag::Unknown);
                self.emit(Op::Await { to, of }, span);
                to
            }
            Expression::YieldExpression(y) => {
                let of = y.argument.as_ref().map(|a| self.expr(a));
                let to = self.temp(TyTag::Unknown);
                self.emit(Op::Yield { to, of, delegate: y.delegate }, span);
                to
            }
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition && is_text(b) => {
                let mut parts = Vec::new();
                self.concat_parts(e, &mut parts);
                let to = self.temp(TyTag::String);
                self.emit(Op::Concat { to, parts }, span);
                to
            }
            Expression::BinaryExpression(b) => {
                let (a, rhs) = (self.expr(&b.left), self.expr(&b.right));
                let op = bin_op(b.operator);
                let tag = match op {
                    BinOp::Eq
                    | BinOp::NotEq
                    | BinOp::StrictEq
                    | BinOp::StrictNotEq
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::In
                    | BinOp::InstanceOf => TyTag::Bool,
                    BinOp::Add => TyTag::Unknown,
                    _ => TyTag::Number,
                };
                let to = self.temp(tag);
                self.emit(Op::Binary { to, op, a, b: rhs }, span);
                to
            }
            Expression::LogicalExpression(l) => {
                let to = self.temp(TyTag::Unknown);
                let left = self.expr(&l.left);
                self.emit(Op::Copy { to, from: left }, span);
                let (right, join) = (self.new_block(), self.new_block());
                let (test, then, otherwise) = match l.operator {
                    LogicalOperator::And => (Test::Truthy, right, join),
                    LogicalOperator::Or => (Test::Truthy, join, right),
                    LogicalOperator::Coalesce => (Test::Nullish, right, join),
                };
                self.terminate(Term::Branch { on: left, test, then, otherwise }, span);
                self.current = right;
                let value = self.expr(&l.right);
                self.emit(Op::Copy { to, from: value }, span);
                self.enter(join, span);
                to
            }
            Expression::ConditionalExpression(c) => {
                let to = self.temp(TyTag::Unknown);
                let (then, otherwise, join) = (self.new_block(), self.new_block(), self.new_block());
                self.cond(&c.test, then, otherwise);
                self.current = then;
                let value = self.expr(&c.consequent);
                self.emit(Op::Copy { to, from: value }, span);
                self.goto(join, span);
                self.current = otherwise;
                let value = self.expr(&c.alternate);
                self.emit(Op::Copy { to, from: value }, span);
                self.enter(join, span);
                to
            }
            Expression::UnaryExpression(u) => match u.operator {
                UnaryOperator::Delete => {
                    let to = self.temp(TyTag::Bool);
                    match u.argument.without_parentheses().as_member_expression() {
                        Some(member) => {
                            let (base, key) = self.member_place(member);
                            self.emit(Op::Delete { to, base, key }, span);
                        }
                        None => {
                            self.expr(&u.argument);
                            self.emit(Op::Const { to, value: Const::Bool(true) }, span);
                        }
                    }
                    to
                }
                operator => {
                    let a = self.expr(&u.argument);
                    let (op, tag) = match operator {
                        UnaryOperator::LogicalNot => (UnOp::Not, TyTag::Bool),
                        UnaryOperator::UnaryNegation => (UnOp::Neg, TyTag::Unknown),
                        UnaryOperator::UnaryPlus => (UnOp::Plus, TyTag::Number),
                        UnaryOperator::BitwiseNot => (UnOp::BitNot, TyTag::Unknown),
                        UnaryOperator::Typeof => (UnOp::TypeOf, TyTag::String),
                        UnaryOperator::Void | UnaryOperator::Delete => (UnOp::Void, TyTag::Undefined),
                    };
                    let to = self.temp(tag);
                    self.emit(Op::Unary { to, op, a }, span);
                    to
                }
            },
            Expression::UpdateExpression(u) => {
                let (current, place) = self.read_simple(&u.argument, span);
                let one = self.constant(Const::Number(1.0), span);
                let next = self.temp(TyTag::Number);
                let op = if u.operator == UpdateOperator::Increment { BinOp::Add } else { BinOp::Sub };
                self.emit(Op::Binary { to: next, op, a: current, b: one }, span);
                self.write_place(place, &u.argument, next, span);
                if u.prefix { next } else { current }
            }
            Expression::CallExpression(call) => self.call(call, span),
            Expression::NewExpression(n) => {
                let callee = match n.callee.without_parentheses() {
                    Expression::Identifier(id) if symbol(self.cx, id).is_none() => CalleeRef::Global(self.atom(&id.name)),
                    callee => CalleeRef::Value(self.expr(callee)),
                };
                let args = self.arguments(&n.arguments);
                let tag = match &callee {
                    CalleeRef::Global(atom) => constructor_tag(&self.atoms_text(*atom)),
                    _ => TyTag::Unknown,
                };
                let to = self.temp(tag);
                self.emit(Op::Call { to, callee, this: None, args, new: true }, span);
                to
            }
            Expression::ChainExpression(c) => {
                let short = self.new_block();
                let to = self.temp(TyTag::Unknown);
                let value = self.chain_element(&c.expression, short);
                self.emit(Op::Copy { to, from: value }, span);
                let join = self.new_block();
                self.goto(join, span);
                self.current = short;
                self.emit(Op::Const { to, value: Const::Undefined }, span);
                self.enter(join, span);
                to
            }
            Expression::ParenthesizedExpression(p) => self.expr(&p.expression),
            Expression::SequenceExpression(s) => {
                let mut last = None;
                for e in &s.expressions {
                    last = Some(self.expr(e));
                }
                last.unwrap_or_else(|| self.constant(Const::Undefined, span))
            }
            Expression::TaggedTemplateExpression(t) => {
                let tag_value = self.expr(&t.tag);
                let strings = self.temp(TyTag::Array);
                self.emit(Op::Alloc { to: strings, kind: AllocKind::Array }, span);
                let mut args = vec![Arg { value: strings, spread: false }];
                for e in &t.quasi.expressions {
                    let value = self.expr(e);
                    args.push(Arg { value, spread: false });
                }
                let to = self.temp(TyTag::Unknown);
                self.emit(Op::Call { to, callee: CalleeRef::Value(tag_value), this: None, args, new: false }, span);
                to
            }
            Expression::ImportExpression(i) => {
                let source = self.expr(&i.source);
                let mut args = vec![Arg { value: source, spread: false }];
                if let Some(options) = &i.options {
                    let value = self.expr(options);
                    args.push(Arg { value, spread: false });
                }
                let to = self.temp(TyTag::Promise);
                let callee = CalleeRef::Global(self.atom("import"));
                self.emit(Op::Call { to, callee, this: None, args, new: false }, span);
                to
            }
            Expression::PrivateInExpression(p) => {
                let key = self.atom(&format!("#{}", p.left.name));
                let a = self.constant(Const::String(key), span);
                let object = self.expr(&p.right);
                let to = self.temp(TyTag::Bool);
                self.emit(Op::Binary { to, op: BinOp::In, a, b: object }, span);
                to
            }
            Expression::ImportMeta(_) | Expression::NewTarget(_) => {
                let name = if matches!(e, Expression::ImportMeta(_)) { "import.meta" } else { "new.target" };
                let slot = Slot::Global(self.atom(name));
                let to = self.temp(TyTag::Unknown);
                self.emit(Op::LoadOuter { to, slot }, span);
                to
            }
            Expression::JSXElement(element) => self.jsx_element(element),
            Expression::JSXFragment(fragment) => self.jsx_fragment(fragment),
            Expression::TSAsExpression(a) => {
                let claim = match &a.type_annotation {
                    TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "const") => {
                        Claim::Const
                    }
                    t => Claim::As(tag_of_type(t)),
                };
                self.assert(&a.expression, claim, span)
            }
            Expression::TSSatisfiesExpression(a) => self.assert(&a.expression, Claim::Satisfies, span),
            Expression::TSTypeAssertion(a) => {
                let claim = Claim::As(tag_of_type(&a.type_annotation));
                self.assert(&a.expression, claim, span)
            }
            Expression::TSNonNullExpression(a) => self.assert(&a.expression, Claim::NonNull, span),
            Expression::TSInstantiationExpression(i) => self.expr(&i.expression),
            Expression::V8IntrinsicExpression(v) => {
                let args = self.arguments(&v.arguments);
                let to = self.temp(TyTag::Unknown);
                let callee = CalleeRef::Global(self.atom(&format!("%{}", v.name)));
                self.emit(Op::Call { to, callee, this: None, args, new: false }, span);
                to
            }
            member => match member.as_member_expression() {
                Some(member) => {
                    let (base, key) = self.member_place(member);
                    let to = self.temp(TyTag::Unknown);
                    self.emit(Op::Load { to, base, key }, span);
                    to
                }
                None => self.constant(Const::Undefined, span),
            },
        }
    }

    fn atoms_text(&self, atom: Atom) -> String {
        self.atoms.text(atom).to_string()
    }

    fn assert(&mut self, e: &'a Expression<'a>, claim: Claim, span: Span) -> Local {
        let from = self.expr(e);
        let tag = match claim {
            Claim::As(tag) if tag != TyTag::Unknown => tag,
            _ => self.locals[from as usize].tag,
        };
        let to = self.temp(tag);
        self.emit(Op::Assert { to, from, claim }, span);
        to
    }

    fn closure(&mut self, span: oxc_span::Span, at: Span) -> Local {
        let to = self.temp(TyTag::Function);
        match self.function_index(span) {
            Some(function) => self.emit(Op::Closure { to, function }, at),
            None => self.emit(Op::Const { to, value: Const::Undefined }, at),
        }
        to
    }

    /// Keep instance methods apart from static ones, even when both use the same key.
    fn class(&mut self, class: &'a Class<'a>) -> Local {
        let span = self.at(class.span);
        if let Some(heritage) = &class.heritage {
            self.expr(&heritage.expression);
        }
        let to = self.temp(TyTag::Function);
        self.emit(Op::Alloc { to, kind: AllocKind::Class }, span);
        let prototype = self.temp(TyTag::Unknown);
        self.emit(Op::Alloc { to: prototype, kind: AllocKind::Class }, span);
        let key = Key::Static(self.atom("prototype"));
        self.emit(Op::Store { base: to, key, from: prototype }, span);
        for element in &class.body.body {
            match element {
                ClassElement::MethodDefinition(m) => {
                    let key = self.property_key(&m.key);
                    let from = self.closure(m.value.span, self.at(m.span));
                    let base = if m.r#static { to } else { prototype };
                    self.emit(Op::Store { base, key, from }, self.at(m.span));
                }
                ClassElement::PropertyDefinition(p) => {
                    // An initializer runs at construction; a function value is created then too.
                    if let Some(value) = &p.value
                        && matches!(value.without_parentheses(), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                    {
                        let key = self.property_key(&p.key);
                        let from = self.closure(value.without_parentheses().span(), self.at(p.span));
                        let base = if p.r#static { to } else { prototype };
                        self.emit(Op::Store { base, key, from }, self.at(p.span));
                    }
                }
                ClassElement::StaticBlock(s) => self.statements(&s.body),
                ClassElement::AccessorProperty(_) | ClassElement::TSIndexSignature(_) => {}
            }
        }
        to
    }

    fn template(&mut self, t: &'a TemplateLiteral<'a>, span: Span) -> Local {
        let mut parts = Vec::new();
        for (i, quasi) in t.quasis.iter().enumerate() {
            let text = quasi.value.cooked.map_or_else(|| quasi.value.raw.to_string(), |text| cooked!(text));
            if !text.is_empty() {
                parts.push(Piece::Text(self.atom(&text)));
            }
            if let Some(e) = t.expressions.get(i) {
                parts.push(Piece::Hole(self.expr(e)));
            }
        }
        let to = self.temp(TyTag::String);
        self.emit(Op::Concat { to, parts }, span);
        to
    }

    /// The pieces of a `+` chain that builds a string.
    fn concat_parts(&mut self, e: &'a Expression<'a>, parts: &mut Vec<Piece>) {
        match e.without_parentheses() {
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition && is_text(b) => {
                self.concat_parts(&b.left, parts);
                self.concat_parts(&b.right, parts);
            }
            Expression::StringLiteral(s) => parts.push(Piece::Text(self.atom(&js(s)))),
            e => parts.push(Piece::Hole(self.expr(e))),
        }
    }

    fn assignment(&mut self, a: &'a AssignmentExpression<'a>, span: Span) -> Local {
        if a.operator == AssignmentOperator::Assign {
            let value = self.expr(&a.right);
            self.assign_target(&a.left, value, span);
            return value;
        }
        let Some(simple) = a.left.as_simple_assignment_target() else {
            return self.expr(&a.right);
        };
        let (current, place) = self.read_simple(simple, span);
        if let Some(logical) = a.operator.to_logical_operator() {
            let to = self.temp(TyTag::Unknown);
            self.emit(Op::Copy { to, from: current }, span);
            let (write, join) = (self.new_block(), self.new_block());
            let (test, then, otherwise) = match logical {
                LogicalOperator::And => (Test::Truthy, write, join),
                LogicalOperator::Or => (Test::Truthy, join, write),
                LogicalOperator::Coalesce => (Test::Nullish, write, join),
            };
            self.terminate(Term::Branch { on: current, test, then, otherwise }, span);
            self.current = write;
            let value = self.expr(&a.right);
            self.write_place(place, simple, value, span);
            self.emit(Op::Copy { to, from: value }, span);
            self.enter(join, span);
            return to;
        }
        let right = self.expr(&a.right);
        let op = bin_op(a.operator.to_binary_operator().expect("a compound assignment has a binary operator"));
        let to = self.temp(if op == BinOp::Add { TyTag::Unknown } else { TyTag::Number });
        self.emit(Op::Binary { to, op, a: current, b: right }, span);
        self.write_place(place, simple, to, span);
        to
    }

    /// Reads a simple target before a compound write, keeping the place so the write reuses it.
    fn read_simple(&mut self, target: &'a SimpleAssignmentTarget<'a>, span: Span) -> (Local, Option<(Local, Key)>) {
        match target {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => (self.read_reference(id), None),
            SimpleAssignmentTarget::TSAsExpression(e) => (self.expr(&e.expression), None),
            SimpleAssignmentTarget::TSSatisfiesExpression(e) => (self.expr(&e.expression), None),
            SimpleAssignmentTarget::TSNonNullExpression(e) => (self.expr(&e.expression), None),
            SimpleAssignmentTarget::TSTypeAssertion(e) => (self.expr(&e.expression), None),
            target => match target.as_member_expression() {
                Some(member) => {
                    let (base, key) = self.member_place(member);
                    let to = self.temp(TyTag::Unknown);
                    self.emit(Op::Load { to, base, key: key.clone() }, span);
                    (to, Some((base, key)))
                }
                None => (self.constant(Const::Undefined, span), None),
            },
        }
    }

    fn write_place(&mut self, place: Option<(Local, Key)>, target: &'a SimpleAssignmentTarget<'a>, value: Local, span: Span) {
        match place {
            Some((base, key)) => self.emit(Op::Store { base, key, from: value }, span),
            None => self.assign_simple(target, value, span),
        }
    }

    fn arguments(&mut self, arguments: &'a [Argument<'a>]) -> Vec<Arg> {
        arguments
            .iter()
            .map(|argument| match argument {
                Argument::SpreadElement(s) => Arg { value: self.expr(&s.argument), spread: true },
                argument => {
                    let value = match argument.as_expression() {
                        Some(e) => self.expr(e),
                        None => self.constant(Const::Undefined, self.at(argument.span())),
                    };
                    Arg { value, spread: false }
                }
            })
            .collect()
    }

    fn call(&mut self, call: &'a CallExpression<'a>, span: Span) -> Local {
        self.call_in_chain(call, span, None)
    }

    /// A call; inside an optional chain, `short` is where a nullish link jumps.
    fn call_in_chain(&mut self, call: &'a CallExpression<'a>, span: Span, short: Option<BlockId>) -> Local {
        let site = self.calls.get(&(call.span.start, call.span.end)).copied();
        let callee = call.callee.without_parentheses();
        let (this, func, key) = match callee.as_member_expression() {
            Some(member) => {
                let base = self.chain_operand(member.object(), short);
                if member.optional()
                    && let Some(short) = short
                {
                    self.short_circuit(base, short, span);
                }
                let key = match member {
                    MemberExpression::StaticMemberExpression(m) => Some(self.atom(&m.property.name)),
                    MemberExpression::PrivateFieldExpression(m) => Some(self.atom(&format!("#{}", m.field.name))),
                    MemberExpression::ComputedMemberExpression(m) => {
                        let key = self.computed_key(&m.expression);
                        let method = self.temp(TyTag::Unknown);
                        self.emit(Op::Load { to: method, base, key }, span);
                        if site.is_none() {
                            let args = self.arguments(&call.arguments);
                            let to = self.temp(TyTag::Unknown);
                            let callee = CalleeRef::Value(method);
                            self.emit(Op::Call { to, callee, this: Some(base), args, new: false }, span);
                            return to;
                        }
                        None
                    }
                };
                (Some(base), None, key)
            }
            None => (None, Some(self.chain_operand(callee, short)), None),
        };
        if call.optional
            && let (Some(short), Some(func)) = (short, func)
        {
            self.short_circuit(func, short, span);
        }
        let args = self.arguments(&call.arguments);
        let callee = match (site, key, func) {
            (Some(site), ..) => CalleeRef::Site(site),
            (None, Some(key), _) => CalleeRef::Member { key },
            (None, None, Some(func)) => CalleeRef::Value(func),
            (None, None, None) => CalleeRef::Global(self.atom("")),
        };
        // A parameter, or a variable that may hold any function, is called as a value: the value is
        // what the domains know about.
        let callee = match (callee, func) {
            (CalleeRef::Site(_), Some(func)) if self.is_value_call(callee_symbol(self.cx, call)) => CalleeRef::Value(func),
            (callee, _) => callee,
        };
        let to = self.temp(TyTag::Unknown);
        self.emit(Op::Call { to, callee, this, args, new: false }, span);
        to
    }

    /// A call of a parameter or a variable that holds a function value: the value is what is known.
    fn is_value_call(&self, symbol: Option<SymbolId>) -> bool {
        let Some(symbol) = symbol else { return false };
        if let Some(local) = self.own(symbol) {
            return local < Local::from(self.params()) || !matches!(self.locals[local as usize].tag, TyTag::Function);
        }
        // A callback captured by a wrapper is still called through the value that
        // LoadOuter just produced. The static call site alone cannot identify it.
        let scoping = self.cx.semantic.scoping();
        let declaration = scoping.symbol_declaration(symbol);
        let Some(owner) = self.file.owners.of(declaration) else { return false };
        let Some(&local) = self.file.vars[owner].get(&symbol) else { return false };
        (local as usize) < self.file.functions[owner].params.len()
            || declared_tag(self.cx.semantic.nodes().kind(declaration), scoping.symbol_flags(symbol).is_const_variable()) != TyTag::Function
    }

    fn short_circuit(&mut self, value: Local, short: BlockId, span: Span) {
        let next = self.new_block();
        self.terminate(Term::Branch { on: value, test: Test::Nullish, then: short, otherwise: next }, span);
        self.current = next;
    }

    /// An operand inside an optional chain: a nested member or call stays in the chain.
    fn chain_operand(&mut self, e: &'a Expression<'a>, short: Option<BlockId>) -> Local {
        let Some(short) = short else { return self.expr(e) };
        match e {
            Expression::CallExpression(call) => self.call_in_chain(call, self.at(call.span), Some(short)),
            Expression::TSNonNullExpression(n) => {
                let from = self.chain_operand(&n.expression, Some(short));
                let to = self.temp(TyTag::Unknown);
                self.emit(Op::Assert { to, from, claim: Claim::NonNull }, self.at(n.span));
                to
            }
            e => match e.as_member_expression() {
                Some(member) => self.member_in_chain(member, short),
                None => self.expr(e),
            },
        }
    }

    fn member_in_chain(&mut self, member: &'a MemberExpression<'a>, short: BlockId) -> Local {
        let span = self.at(member.span());
        let base = self.chain_operand(member.object(), Some(short));
        if member.optional() {
            self.short_circuit(base, short, span);
        }
        let key = match member {
            MemberExpression::StaticMemberExpression(m) => Key::Static(self.atom(&m.property.name)),
            MemberExpression::PrivateFieldExpression(m) => Key::Static(self.atom(&format!("#{}", m.field.name))),
            MemberExpression::ComputedMemberExpression(m) => self.computed_key(&m.expression),
        };
        let to = self.temp(TyTag::Unknown);
        self.emit(Op::Load { to, base, key }, span);
        to
    }

    fn chain_element(&mut self, element: &'a ChainElement<'a>, short: BlockId) -> Local {
        match element {
            ChainElement::CallExpression(call) => self.call_in_chain(call, self.at(call.span), Some(short)),
            ChainElement::TSNonNullExpression(n) => {
                let from = self.chain_operand(&n.expression, Some(short));
                let to = self.temp(TyTag::Unknown);
                self.emit(Op::Assert { to, from, claim: Claim::NonNull }, self.at(n.span));
                to
            }
            element => match element.as_member_expression() {
                Some(member) => self.member_in_chain(member, short),
                None => self.constant(Const::Undefined, Span::default()),
            },
        }
    }

    // JSX.

    fn jsx_element(&mut self, element: &'a JSXElement<'a>) -> Local {
        let span = self.at(element.span);
        let to = self.temp(TyTag::OtherObject);
        self.emit(Op::Alloc { to, kind: AllocKind::Jsx }, span);
        let opening = &element.opening_element;
        let tag = match &opening.name {
            JSXElementName::IdentifierReference(id) => Some(self.read_reference(id)),
            JSXElementName::MemberExpression(m) => {
                let mut object = &m.object;
                loop {
                    match object {
                        JSXMemberExpressionObject::MemberExpression(inner) => object = &inner.object,
                        JSXMemberExpressionObject::IdentifierReference(id) => break Some(self.read_reference(id)),
                        JSXMemberExpressionObject::ThisExpression(t) => break Some(self.this(self.at(t.span))),
                    }
                }
            }
            JSXElementName::ThisExpression(t) => Some(self.this(self.at(t.span))),
            JSXElementName::Identifier(_) | JSXElementName::NamespacedName(_) => None,
        };
        if let Some(tag) = tag {
            let key = Key::Static(self.atom("type"));
            self.emit(Op::Store { base: to, key, from: tag }, span);
        }
        for attribute in &opening.attributes {
            match attribute {
                JSXAttributeItem::Attribute(a) => {
                    let name = match &a.name {
                        JSXAttributeName::Identifier(id) => id.name.to_string(),
                        JSXAttributeName::NamespacedName(n) => format!("{}:{}", n.namespace.name, n.name.name),
                    };
                    let key = Key::Static(self.atom(&name));
                    let at = self.at(a.span);
                    let from = match &a.value {
                        None => self.constant(Const::Bool(true), at),
                        Some(JSXAttributeValue::StringLiteral(s)) => {
                            let atom = self.atom(&js(s));
                            self.constant(Const::String(atom), at)
                        }
                        Some(JSXAttributeValue::ExpressionContainer(c)) => self.jsx_expression(&c.expression, at),
                        Some(JSXAttributeValue::Element(e)) => self.jsx_element(e),
                        Some(JSXAttributeValue::Fragment(f)) => self.jsx_fragment(f),
                    };
                    self.emit(Op::Store { base: to, key, from }, at);
                }
                JSXAttributeItem::SpreadAttribute(s) => {
                    let from = self.expr(&s.argument);
                    self.emit(Op::Spread { to, from, shallow: true }, self.at(s.span));
                }
            }
        }
        self.jsx_children(to, &element.children);
        to
    }

    fn jsx_fragment(&mut self, fragment: &'a JSXFragment<'a>) -> Local {
        let to = self.temp(TyTag::OtherObject);
        self.emit(Op::Alloc { to, kind: AllocKind::Jsx }, self.at(fragment.span));
        self.jsx_children(to, &fragment.children);
        to
    }

    fn jsx_children(&mut self, to: Local, children: &'a [JSXChild<'a>]) {
        for (i, child) in children.iter().enumerate() {
            let key = Key::Index(i as u32);
            let from = match child {
                JSXChild::Text(_) => continue,
                JSXChild::Element(e) => self.jsx_element(e),
                JSXChild::Fragment(f) => self.jsx_fragment(f),
                JSXChild::ExpressionContainer(c) => {
                    if matches!(c.expression, JSXExpression::EmptyExpression(_)) {
                        continue;
                    }
                    self.jsx_expression(&c.expression, self.at(c.span))
                }
                JSXChild::Spread(s) => {
                    let from = self.expr(&s.expression);
                    self.emit(Op::Spread { to, from, shallow: false }, self.at(s.span));
                    continue;
                }
            };
            self.emit(Op::Store { base: to, key, from }, self.at(child.span()));
        }
    }

    fn jsx_expression(&mut self, e: &'a JSXExpression<'a>, span: Span) -> Local {
        match e.as_expression() {
            Some(e) => self.expr(e),
            None => self.constant(Const::Undefined, span),
        }
    }
}

fn element_target<'b, 'a>(element: &'b ArrayAssignmentTargetElement<'a>) -> &'b AssignmentTargetMaybeDefault<'a> {
    match element {
        ArrayAssignmentTargetElement::Elision(_) => unreachable!("elisions are skipped"),
        element => element.as_assignment_target_maybe_default().expect("an element that is no elision is a target"),
    }
}

fn symbol(cx: &Cx, id: &IdentifierReference) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

fn callee_symbol(cx: &Cx, call: &CallExpression) -> Option<SymbolId> {
    match call.callee.without_parentheses() {
        Expression::Identifier(id) => symbol(cx, id),
        _ => None,
    }
}

/// A `+` with a string literal or template on either side builds a string.
fn is_text(b: &oxc_ast::ast::BinaryExpression) -> bool {
    let text = |e: &Expression| match e.without_parentheses() {
        Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => true,
        Expression::BinaryExpression(b) => b.operator == BinaryOperator::Addition && is_text(b),
        _ => false,
    };
    text(&b.left) || text(&b.right)
}

fn bin_op(operator: BinaryOperator) -> BinOp {
    match operator {
        BinaryOperator::Equality => BinOp::Eq,
        BinaryOperator::Inequality => BinOp::NotEq,
        BinaryOperator::StrictEquality => BinOp::StrictEq,
        BinaryOperator::StrictInequality => BinOp::StrictNotEq,
        BinaryOperator::LessThan => BinOp::Lt,
        BinaryOperator::LessEqualThan => BinOp::Le,
        BinaryOperator::GreaterThan => BinOp::Gt,
        BinaryOperator::GreaterEqualThan => BinOp::Ge,
        BinaryOperator::Addition => BinOp::Add,
        BinaryOperator::Subtraction => BinOp::Sub,
        BinaryOperator::Multiplication => BinOp::Mul,
        BinaryOperator::Division => BinOp::Div,
        BinaryOperator::Remainder => BinOp::Rem,
        BinaryOperator::Exponential => BinOp::Exp,
        BinaryOperator::ShiftLeft => BinOp::Shl,
        BinaryOperator::ShiftRight => BinOp::Shr,
        BinaryOperator::ShiftRightZeroFill => BinOp::UShr,
        BinaryOperator::BitwiseOR => BinOp::BitOr,
        BinaryOperator::BitwiseXOR => BinOp::BitXor,
        BinaryOperator::BitwiseAnd => BinOp::BitAnd,
        BinaryOperator::In => BinOp::In,
        BinaryOperator::Instanceof => BinOp::InstanceOf,
    }
}

/// The tag a variable's or a class field's declaration gives it: its annotation, or the initializer
/// of a `const` or a `readonly` field.
pub fn declared_tag(kind: AstKind, constant: bool) -> TyTag {
    match kind {
        AstKind::VariableDeclarator(d) => match (&d.type_annotation, &d.init) {
            (Some(t), _) => tag_of_type(&t.type_annotation),
            (None, Some(init)) if constant => syntax_tag(init),
            _ => TyTag::Unknown,
        },
        AstKind::PropertyDefinition(p) => match (&p.type_annotation, &p.value) {
            (Some(t), _) => tag_of_type(&t.type_annotation),
            (None, Some(value)) if constant => syntax_tag(value),
            _ => TyTag::Unknown,
        },
        AstKind::FormalParameter(p) => p.type_annotation.as_ref().map_or(TyTag::Unknown, |t| tag_of_type(&t.type_annotation)),
        AstKind::Function(_) | AstKind::Class(_) => TyTag::Function,
        _ => TyTag::Unknown,
    }
}

/// What an initializer's syntax alone says it is.
fn syntax_tag(e: &Expression) -> TyTag {
    match e.without_parentheses() {
        Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => TyTag::String,
        Expression::NumericLiteral(_) => TyTag::Number,
        Expression::BooleanLiteral(_) => TyTag::Bool,
        Expression::BigIntLiteral(_) => TyTag::BigInt,
        Expression::NullLiteral(_) => TyTag::Null,
        Expression::RegExpLiteral(_) => TyTag::Regex,
        Expression::ArrayExpression(_) => TyTag::Array,
        Expression::ObjectExpression(_) => TyTag::PlainObject,
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) | Expression::ClassExpression(_) => TyTag::Function,
        Expression::NewExpression(n) => match n.callee.without_parentheses() {
            Expression::Identifier(id) => constructor_tag(&id.name),
            _ => TyTag::Unknown,
        },
        Expression::TSAsExpression(a) => match tag_of_type(&a.type_annotation) {
            TyTag::Unknown => syntax_tag(&a.expression),
            tag => tag,
        },
        Expression::TSSatisfiesExpression(a) => syntax_tag(&a.expression),
        _ => TyTag::Unknown,
    }
}

/// What `new Name()` makes, for the platform's constructors.
fn constructor_tag(name: &str) -> TyTag {
    match name {
        "Map" | "WeakMap" => TyTag::Map,
        "Set" | "WeakSet" => TyTag::Set,
        "WeakRef" => TyTag::WeakRef,
        "Array" => TyTag::Array,
        "Promise" => TyTag::Promise,
        "RegExp" => TyTag::Regex,
        "Date" => TyTag::Date,
        "Object" => TyTag::PlainObject,
        "Error" | "TypeError" | "RangeError" | "SyntaxError" | "ReferenceError" | "EvalError" | "URIError" | "AggregateError" => {
            TyTag::Error
        }
        _ => TyTag::Unknown,
    }
}

/// What a type annotation says a value is, its `null` and `undefined` members aside.
fn tag_of_type(t: &TSType) -> TyTag {
    match t {
        TSType::TSStringKeyword(_) | TSType::TSTemplateLiteralType(_) => TyTag::String,
        TSType::TSNumberKeyword(_) => TyTag::Number,
        TSType::TSBooleanKeyword(_) => TyTag::Bool,
        TSType::TSBigIntKeyword(_) => TyTag::BigInt,
        TSType::TSSymbolKeyword(_) => TyTag::Symbol,
        TSType::TSArrayType(_) | TSType::TSTupleType(_) => TyTag::Array,
        TSType::TSTypeLiteral(_) | TSType::TSMappedType(_) => TyTag::PlainObject,
        TSType::TSFunctionType(_) | TSType::TSConstructorType(_) => TyTag::Function,
        TSType::TSParenthesizedType(p) => tag_of_type(&p.type_annotation),
        TSType::TSTypeOperatorType(o) => match tag_of_type(&o.type_annotation) {
            TyTag::Array => TyTag::Array,
            _ => TyTag::Unknown,
        },
        TSType::TSUnionType(u) => {
            let mut tags = u.types.iter().filter(|t| !matches!(t, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_)));
            match (tags.next(), tags.next()) {
                (Some(only), None) => tag_of_type(only),
                _ => TyTag::Unknown,
            }
        }
        TSType::TSTypeReference(r) => match &r.type_name {
            TSTypeName::IdentifierReference(id) => match id.name.as_str() {
                "Array" | "ReadonlyArray" => TyTag::Array,
                "Map" | "ReadonlyMap" | "WeakMap" => TyTag::Map,
                "Set" | "ReadonlySet" | "WeakSet" => TyTag::Set,
                "Promise" | "PromiseLike" => TyTag::Promise,
                "RegExp" => TyTag::Regex,
                "Date" => TyTag::Date,
                "Error" => TyTag::Error,
                "Record" => TyTag::PlainObject,
                "Function" => TyTag::Function,
                _ => TyTag::Unknown,
            },
            _ => TyTag::Unknown,
        },
        _ => TyTag::Unknown,
    }
}

/// Reverse postorder from the entry over normal and unwind edges, loop heads marked.
fn order(body: &FlowBody) -> Vec<(BlockId, bool)> {
    let count = body.blocks.len();
    let successors = |block: BlockId| body.successors(block).chain(body.blocks[block as usize].unwind);
    let mut state = vec![0u8; count]; // 0 unseen, 1 on the stack, 2 done
    let mut head = vec![false; count];
    let mut post = Vec::with_capacity(count);
    let mut stack: Vec<(BlockId, Vec<BlockId>)> = vec![(0, successors(0).collect())];
    state[0] = 1;
    while let Some((block, pending)) = stack.last_mut() {
        match pending.pop() {
            Some(next) => match state[next as usize] {
                0 => {
                    state[next as usize] = 1;
                    let next_successors: Vec<BlockId> = successors(next).collect();
                    stack.push((next, next_successors));
                }
                1 => head[next as usize] = true,
                _ => {}
            },
            None => {
                state[*block as usize] = 2;
                post.push(*block);
                stack.pop();
            }
        }
    }
    post.into_iter().rev().map(|block| (block, head[block as usize])).collect()
}

/// A string literal's text; lone surrogates as replacement characters.
fn js(literal: &oxc_ast::ast::StringLiteral) -> String {
    cooked!(literal.value)
}
