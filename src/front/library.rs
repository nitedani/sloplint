//! Read installed code for summaries, without running any lint rules.

use super::extract::{self, ImportBindings};
use super::local::{self, Cx, LineIndex};
pub use super::resolve::{Disk, Edge, Runtime};
use super::{FilePolicy, flow, functions};
use crate::config::Policy;
use crate::model::{
    Export, ExportSource, FileFacts, FileKind, Function, Import, ImportKind, JsxRuntime, NameUses, RepoPath, Seams, SourceFacts,
};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, AssignmentOperator, AssignmentTarget, BindingPattern, CallExpression, Expression, IdentifierReference, ObjectExpression,
    ObjectPropertyKind, Statement,
};
use oxc_semantic::{SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone)]
pub struct Module {
    pub facts: FileFacts,
    /// Imports evaluated on load, then those evaluated only when their containing function runs.
    pub loads: BTreeMap<Option<usize>, Vec<usize>>,
    pub initializers: BTreeSet<usize>,
    pub eager: BTreeSet<(usize, String)>,
    pub top_level: BTreeMap<String, Vec<usize>>,
    pub exported: BTreeMap<String, Vec<usize>>,
    pub factories: BTreeSet<usize>,
}

/// The facts of one library file, or `None` when the parser rejects it: what linking and the flow
/// engines read (imports, exports, functions and their bodies), nothing else.
pub fn facts(path: &RepoPath, text: &str, policy: &Policy) -> Option<Module> {
    let allocator = Allocator::default();
    let parsed = super::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let lines = LineIndex::new(text);
    let semantic = SemanticBuilder::new().with_build_nodes(true).with_cfg(true).build(&parsed.program).semantic;
    let file = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, bin: false, policy };
    let cx = Cx::new(&semantic, path, &lines, FileKind::Source, &file);
    let (mut module, alternatives) = imports(&cx);
    bind(&cx, &module.imports, &mut module.bindings);
    for (symbol, (import, name)) in &module.bindings {
        for export in cx.index().exported(*symbol) {
            if let Some(e) = module.exports.iter_mut().find(|e| e.name == *export && matches!(e.source, ExportSource::Local { .. })) {
                e.source = if name == "*" {
                    ExportSource::Namespace { import: *import }
                } else {
                    ExportSource::Reexport { import: *import, name: name.clone() }
                };
            }
        }
    }
    let mut functions = functions::functions_for_library(&cx, &module.bindings);
    let commonjs = CommonJs::read(&cx, &module.bindings, &module.imports, &mut functions);
    let CommonJs { exports, stars, initializers, factories, .. } = commonjs;
    module.exports.extend(exports);
    module.stars.extend(stars);
    let lowered = flow::lower(&cx, &functions, &module.bindings);
    let mut eager = BTreeSet::new();
    for (&symbol, (import, name)) in &module.bindings {
        for reference in cx.semantic.scoping().get_resolved_references(symbol) {
            if !extract::is_value_read(reference) || cx.index().owner(reference.node_id()).is_some() {
                continue;
            }
            let member = match cx.parent(reference.node_id()).1 {
                AstKind::ExportSpecifier(_) => continue,
                AstKind::StaticMemberExpression(m) if matches!(name.as_str(), "*" | "default") => m.property.name.to_string(),
                _ => name.clone(),
            };
            eager.insert((*import, member));
        }
    }
    let mut loads = BTreeMap::<_, Vec<_>>::new();
    let mut owners = alternatives;
    for node in cx.nodes() {
        let span = match node.kind() {
            AstKind::ImportExpression(i) => i.source.span(),
            AstKind::CallExpression(c) if matches!(&c.callee, Expression::Identifier(id) if id.name == "require" && is_global(&cx,id)) => {
                let Some(arg) = c.arguments.first() else { continue };
                arg.span()
            }
            _ => continue,
        };
        owners.insert(span.start, cx.index().owner(node.id()));
    }
    for (i, import) in module.imports.iter().enumerate() {
        if !matches!(Edge::of(import), None | Some(Edge::Type)) {
            let owner = owners.get(&import.span.start).copied().flatten();
            loads.entry(owner).or_default().push(i);
        }
    }
    let facts = FileFacts::from(SourceFacts {
        path: path.clone(),
        kind: FileKind::Source,
        parsed: true,
        imports: module.imports,
        exports: module.exports,
        stars: module.stars,
        globs: Vec::new(),
        open_imports: Vec::new(),
        config_paths: Vec::new(),
        suppressions: Vec::new(),
        functions,
        statements: Vec::new(),
        types: Vec::new(),
        shapes: Vec::new(),
        member_reads: Vec::new(),
        env_reads: extract::env_reads(&cx),
        comment_refs: Vec::new(),
        decisions: Vec::new(),
        components: Vec::new(),
        class_states: Vec::new(),
        module_state_slots: Vec::new(),
        seams: Seams::default(),
        async_traces: Vec::new(),
        renders: Vec::new(),
        names: NameUses::default(),
        unions: Vec::new(),
        literal_tests: Vec::new(),
        decls: Vec::new(),
        machines: Vec::new(),
        casts: Vec::new(),
        initializer: lowered.initializer,
        flows: lowered.flows,
        atoms: lowered.atoms,
        regexes: lowered.regexes,
        imported_sites: Vec::new(),
        type_exposers: Vec::new(),
        references: Default::default(),
        lines: (0, 0),
        rewrites: Default::default(),
        constant_dial: Default::default(),
        wire_identity: Default::default(),
        transaction: Default::default(),
        listener_dispatch: Default::default(),
        retry_protocol: Default::default(),
        literal_catalog: Default::default(),
        constructor_projection: Default::default(),
        regexp_language: Default::default(),
        index_policy: Default::default(),
        import_emission: Default::default(),
        response_encoding: Default::default(),
        generated_encoder: Default::default(),
        retry_snapshot: Default::default(),
        length_unit: Default::default(),
        abort_compositions: Vec::new(),
        issue_paths: Vec::new(),
    });
    let mut top_level = BTreeMap::<_, Vec<_>>::new();
    let mut exported = BTreeMap::<_, Vec<_>>::new();
    for (i, f) in facts.functions.iter().enumerate() {
        if f.top_level
            && let Some(name) = &f.name
        {
            top_level.entry(name.clone()).or_default().push(i);
        }
        for name in f.exported_as.iter().chain(&f.class) {
            exported.entry(name.clone()).or_default().push(i);
        }
    }
    Some(Module { facts, loads, initializers, eager, top_level, exported, factories })
}

/// Keep the same import identities when an implementation moves across the package boundary.
pub(super) fn imports(cx: &Cx) -> (extract::ModuleFacts, BTreeMap<u32, Option<usize>>) {
    let mut module = extract::module(cx);
    // Keep finite alternatives as separate imports, each tied to its enclosing function.
    let mut alternatives = BTreeMap::new();
    for node in cx.nodes() {
        let AstKind::ImportExpression(call) = node.kind() else { continue };
        if !matches!(call.source.get_inner_expression(), Expression::ConditionalExpression(_)) {
            continue;
        }
        let mut todo = vec![&call.source];
        while let Some(expr) = todo.pop() {
            match expr.get_inner_expression() {
                Expression::ConditionalExpression(c) => todo.extend([&c.consequent, &c.alternate]),
                Expression::StringLiteral(literal) if let Some(value) = literal.value.as_str() => {
                    let span = literal.span;
                    alternatives.insert(span.start, cx.index().owner(node.id()));
                    module.imports.push(Import {
                        specifier: value.into(),
                        kind: ImportKind::Dynamic,
                        type_only: false,
                        span: cx.span(span.start, span.end),
                        anchor: String::new(),
                        uses: crate::model::Uses::All { type_only: false },
                    });
                }
                _ => {}
            }
        }
    }
    (module, alternatives)
}

/// Follow immutable namespace selections and destructuring using symbol identities, including renamed bindings.
pub fn bind(cx: &Cx, imports: &[Import], bindings: &mut ImportBindings) {
    bindings.extend(requires(cx, imports));
    for node in cx.nodes() {
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let Some(init) = d.init.as_ref() else { continue };
        let (base, member) = match init.get_inner_expression() {
            Expression::Identifier(id) => (id, None),
            Expression::StaticMemberExpression(m) => {
                let Expression::Identifier(id) = m.object.get_inner_expression() else { continue };
                (id, Some(m.property.name.to_string()))
            }
            _ => continue,
        };
        let Some((import, name)) = cx.index().symbol(base).and_then(|s| bindings.get(&s)).cloned() else { continue };
        let namespace = matches!(name.as_str(), "*" | "default");
        let mut bind = |symbol: Option<SymbolId>, key: String| {
            if let Some(symbol) = symbol
                && !cx.semantic.scoping().symbol_is_mutated(symbol)
            {
                bindings.insert(symbol, (import, key));
            }
        };
        match &d.id {
            BindingPattern::BindingIdentifier(id) if namespace || member.is_none() => bind(id.symbol_id.get(), member.unwrap_or(name)),
            BindingPattern::ObjectPattern(pattern) if namespace && member.is_none() => {
                for p in &pattern.properties {
                    if let (Some(key), Some(id)) = (local::key_name(&p.key), p.value.get_binding_identifier()) {
                        bind(id.symbol_id.get(), key.to_string());
                    }
                }
            }
            _ => {}
        }
    }
}

/// The bindings `require()` of a literal creates, as an `import` declaration's would: `const m =
/// require('x')` binds the namespace, `const { a } = require('x')` binds `a`.
fn requires(cx: &Cx, imports: &[Import]) -> ImportBindings {
    let mut out = ImportBindings::new();
    for node in cx.nodes() {
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let Some(import) = d.init.as_ref().and_then(|init| required(cx, imports, init)) else { continue };
        match &d.id {
            BindingPattern::BindingIdentifier(id) => out.extend(id.symbol_id.get().map(|s| (s, (import, "*".to_string())))),
            BindingPattern::ObjectPattern(pattern) => {
                for property in &pattern.properties {
                    let (Some(key), Some(id)) = (local::key_name(&property.key), property.value.get_binding_identifier()) else { continue };
                    out.extend(id.symbol_id.get().map(|s| (s, (import, key.to_string()))));
                }
            }
            _ => {}
        }
    }
    out.retain(|symbol, _| !cx.semantic.scoping().symbol_is_mutated(*symbol));
    out
}

/// The import of `require('lit')`, or a literal dynamic import, possibly awaited.
fn required(cx: &Cx, imports: &[Import], e: &Expression) -> Option<usize> {
    let expression = match e.get_inner_expression() {
        Expression::AwaitExpression(a) => a.argument.get_inner_expression(),
        e => e,
    };
    if let Expression::ImportExpression(i) = expression {
        return imports.iter().position(|import| import.kind == ImportKind::Dynamic && import.span.start == i.source.span().start);
    }
    let Expression::CallExpression(call) = expression else { return None };
    require_call(cx, imports, call)
}

fn require_call(cx: &Cx, imports: &[Import], call: &CallExpression) -> Option<usize> {
    let Expression::Identifier(callee) = &call.callee else { return None };
    if callee.name != "require" || !is_global(cx, callee) {
        return None;
    }
    let [Argument::StringLiteral(literal)] = call.arguments.as_slice() else { return None };
    imports.iter().position(|i| i.kind == ImportKind::Require && i.span.start == literal.span.start)
}

/// A name no declaration in the file binds: CommonJS's `exports`, `module` and `require`.
fn is_global(cx: &Cx, id: &IdentifierReference) -> bool {
    id.reference_id.get().is_none_or(|r| cx.semantic.scoping().get_reference(r).symbol_id().is_none())
}

/// What an exported expression is.
enum Value {
    /// A function of the file, by index.
    Function(usize),
    /// A name an import brings in; `*` for its namespace.
    Import(usize, String),
    /// Any other value of the file.
    Local,
    /// `void 0`: the placeholder compilers assign before the real export.
    Nothing,
}

/// An export a bundler's helper defines as a getter: its name, what the getter returns, and where.
type Getter = (String, Value, Span);

/// The CommonJS exports of one file: `exports.a = …`, `module.exports = …`,
/// `Object.defineProperty(exports, 'a', { get })`, and the re-export helpers compilers and bundlers
/// emit (`__exportStar(require('./a'), exports)`, a bundler's `__export(target, { a: () => a })`).
struct CommonJs<'c, 's, 'a> {
    cx: &'c Cx<'s, 'a>,
    bindings: &'c ImportBindings,
    imports: &'c [Import],
    functions: &'c mut Vec<Function>,
    exports: Vec<Export>,
    stars: Vec<usize>,
    /// A bundler's export objects, by symbol: the getters a helper call installs on each.
    getters: Vec<(SymbolId, Vec<Getter>)>,
    initializers: BTreeSet<usize>,
    factories: BTreeSet<usize>,
    detached: bool,
}

impl<'c, 's, 'a> CommonJs<'c, 's, 'a> {
    fn read(cx: &'c Cx<'s, 'a>, bindings: &'c ImportBindings, imports: &'c [Import], functions: &'c mut Vec<Function>) -> Self {
        let mut out = CommonJs {
            cx,
            bindings,
            imports,
            functions,
            exports: Vec::new(),
            stars: Vec::new(),
            getters: Vec::new(),
            initializers: BTreeSet::new(),
            factories: BTreeSet::new(),
            detached: false,
        };
        for statement in &cx.semantic.nodes().program().body {
            if let Statement::ExpressionStatement(s) = statement {
                out.expression(&s.expression);
            }
        }
        let mut bootstrap = Bootstrap::default();
        let module = bootstrap.object();
        let exports = bootstrap.object();
        bootstrap.set(&module, "exports".into(), exports);
        bootstrap.statements(&out, &cx.semantic.nodes().program().body);
        out.initializers = std::mem::take(&mut bootstrap.initializers);
        out.factories = std::mem::take(&mut bootstrap.factories);
        for (name, value) in &bootstrap.exported {
            if let Binding::Function(i) = value
                && !out.functions[*i].exported_as.contains(name)
            {
                out.functions[*i].exported_as.push(name.clone());
            }
        }
        let value = bootstrap.get(&module, "exports");
        let fields = match value {
            Binding::Object(i) => std::mem::take(&mut bootstrap.objects[i]),
            Binding::Function(_) => BTreeMap::from([("default".into(), value)]),
            _ => BTreeMap::new(),
        };
        for (name, value) in fields {
            match value {
                Binding::Function(i) => {
                    let span = out.functions[i].span;
                    out.add(&name, Value::Function(i), Span::new(span.start, span.end));
                }
                Binding::Import(i, member) => out.add(&name, Value::Import(i, member), Span::default()),
                _ => {}
            }
        }
        out
    }

    fn expression(&mut self, e: &'c Expression<'a>) {
        match e.get_inner_expression() {
            Expression::SequenceExpression(s) => s.expressions.iter().for_each(|e| self.expression(e)),
            Expression::AssignmentExpression(_) => self.assignments(e),
            Expression::CallExpression(call) => self.call(call),
            _ => {}
        }
    }

    /// `exports.a = exports.b = value`, `module.exports = value`.
    fn assignments(&mut self, e: &'c Expression<'a>) {
        let mut targets = Vec::new();
        let mut value = e.get_inner_expression();
        while let Expression::AssignmentExpression(a) = value
            && a.operator == AssignmentOperator::Assign
        {
            targets.push(&a.left);
            value = a.right.get_inner_expression();
        }
        for target in targets.into_iter().rev() {
            match self.target(target) {
                Some(Some(name)) => {
                    let found = self.value(value);
                    self.add(name, found, value.span());
                }
                Some(None) => {
                    self.detached = true;
                    for f in &mut *self.functions {
                        f.exported_as.retain(|n| !self.exports.iter().any(|e| e.name == *n));
                    }
                    self.exports.clear();
                    self.stars.clear();
                    self.whole(value);
                }
                None => {}
            }
        }
    }

    /// `Some(Some(name))` for `exports.name` and `module.exports.name`, `Some(None)` for `module.exports`.
    fn target(&self, target: &'c AssignmentTarget<'a>) -> Option<Option<&'c str>> {
        let member = target.as_member_expression()?;
        let name = member.static_property_name()?.as_str()?;
        if self.is_exports(member.object()) {
            return Some(Some(name));
        }
        match member.object().get_inner_expression() {
            Expression::Identifier(id) if id.name == "module" && name == "exports" && is_global(self.cx, id) => Some(None),
            _ => None,
        }
    }

    /// `exports` or `module.exports`.
    fn is_exports(&self, e: &Expression) -> bool {
        match e.get_inner_expression() {
            Expression::Identifier(id) => !self.detached && id.name == "exports" && is_global(self.cx, id),
            Expression::StaticMemberExpression(m) => {
                m.property.name == "exports"
                    && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "module" && is_global(self.cx, id))
            }
            _ => false,
        }
    }

    fn call(&mut self, call: &'c CallExpression<'a>) {
        let args: Vec<&'c Expression<'a>> = call.arguments.iter().filter_map(Argument::as_expression).collect();
        // `Object.defineProperty(exports, 'a', { enumerable: true, get: function () { return m.a } })`.
        if callee_is(self.cx, &call.callee, "Object", "defineProperty") {
            if let [target, Expression::StringLiteral(name), Expression::ObjectExpression(descriptor), ..] = args.as_slice()
                && self.is_exports(target)
                && let Some(name) = name.value.as_str()
                && let Some(value) = descriptor_value(descriptor)
            {
                let found = self.value(value);
                self.add(name, found, value.span());
            }
            return;
        }
        // `__exportStar(require('./a'), exports)`, `__reExport(target, require('./a'), module.exports)`.
        if args.iter().any(|a| self.is_exports(a)) {
            if let Some(import) = args.iter().find_map(|a| required(self.cx, self.imports, a)) {
                self.stars.push(import);
            }
            return;
        }
        // `Object.keys(m).forEach(function (key) { … exports[key] = m[key] … })`.
        if let Expression::StaticMemberExpression(each) = &call.callee
            && each.property.name == "forEach"
            && let Expression::CallExpression(keys) = each.object.get_inner_expression()
            && callee_is(self.cx, &keys.callee, "Object", "keys")
        {
            if let Some(Argument::Identifier(module)) = keys.arguments.first()
                && let Value::Import(import, name) = self.value_of_identifier(module)
                && name == "*"
                && self.writes_exports(call)
            {
                self.stars.push(import);
            }
            return;
        }
        // A bundler's `__export(target, { a: () => a, b: () => b })`.
        if let [Expression::Identifier(target), Expression::ObjectExpression(all)] = args.as_slice()
            && let Some(symbol) = self.symbol(target)
            && let Some(getters) = self.getters_of(all)
        {
            self.getters.push((symbol, getters));
        }
    }

    /// Whether the call's text writes `exports`: the loop of a star re-export.
    fn writes_exports(&self, call: &CallExpression) -> bool {
        self.cx.nodes().any(|n| {
            matches!(n.kind(), AstKind::IdentifierReference(id)
                if id.name == "exports" && call.span.contains_inclusive(id.span) && is_global(self.cx, id))
        })
    }

    fn getters_of(&self, all: &'c ObjectExpression<'a>) -> Option<Vec<Getter>> {
        let mut getters = Vec::new();
        for property in &all.properties {
            let ObjectPropertyKind::ObjectProperty(p) = property else { return None };
            let Expression::ArrowFunctionExpression(arrow) = p.value.get_inner_expression() else { return None };
            let returned = arrow.get_expression()?;
            getters.push((local::key_name(&p.key)?.to_string(), self.value(returned), returned.span()));
        }
        (!getters.is_empty()).then_some(getters)
    }

    /// `module.exports = value`.
    fn whole(&mut self, value: &'c Expression<'a>) {
        match value {
            Expression::ObjectExpression(object) => self.object(object),
            // A bundler's `module.exports = __toCommonJS(target)`.
            Expression::CallExpression(call) if required(self.cx, self.imports, value).is_none() => {
                let target = match call.arguments.first() {
                    Some(Argument::Identifier(target)) => self.symbol(target),
                    _ => None,
                };
                match target.and_then(|symbol| self.getters.iter().position(|(s, _)| *s == symbol)) {
                    Some(at) => {
                        for (name, found, span) in std::mem::take(&mut self.getters[at].1) {
                            self.add(&name, found, span);
                        }
                    }
                    None => self.add("default", Value::Local, value.span()),
                }
            }
            Expression::Identifier(id) if let Some(object) = self.declared_object(id) => self.object(object),
            _ => match self.value(value) {
                Value::Import(import, name) if name == "*" => self.stars.push(import),
                found => self.add("default", found, value.span()),
            },
        }
    }

    /// `module.exports = { a, b: c, d() {}, ...require('./e') }`.
    fn object(&mut self, object: &'c ObjectExpression<'a>) {
        for property in &object.properties {
            match property {
                ObjectPropertyKind::ObjectProperty(p) => {
                    let Some(name) = local::key_name(&p.key) else { continue };
                    let found = self.value(&p.value);
                    self.add(name, found, p.span);
                }
                ObjectPropertyKind::MethodProperty(m) => {
                    let Some(name) = local::key_name(&m.key) else { continue };
                    let found = self.function_at(m.value.span);
                    self.add(name, found, m.span);
                }
                ObjectPropertyKind::SpreadProperty(s) => {
                    if let Some(import) = required(self.cx, self.imports, &s.argument) {
                        self.stars.push(import);
                    }
                }
            }
        }
    }

    fn value(&self, e: &Expression<'a>) -> Value {
        match e.get_inner_expression() {
            Expression::FunctionExpression(f) => self.function_at(f.span),
            Expression::ArrowFunctionExpression(f) => self.function_at(f.span),
            Expression::Identifier(id) => self.value_of_identifier(id),
            Expression::UnaryExpression(u) if u.operator.is_void() => Value::Nothing,
            Expression::StaticMemberExpression(m) => {
                let import = match m.object.get_inner_expression() {
                    Expression::Identifier(id) => match self.value_of_identifier(id) {
                        Value::Import(import, name) if name == "*" => Some(import),
                        _ => None,
                    },
                    object => required(self.cx, self.imports, object),
                };
                import.map_or(Value::Local, |import| Value::Import(import, m.property.name.to_string()))
            }
            other => required(self.cx, self.imports, other).map_or(Value::Local, |import| Value::Import(import, "*".to_string())),
        }
    }

    fn value_of_identifier(&self, id: &IdentifierReference) -> Value {
        if id.name == "undefined" && is_global(self.cx, id) {
            return Value::Nothing;
        }
        let Some(symbol) = self.symbol(id) else { return Value::Local };
        if let Some((import, name)) = self.bindings.get(&symbol) {
            return Value::Import(*import, name.clone());
        }
        let declaration = self.cx.semantic.scoping().symbol_declaration(symbol);
        match self.cx.semantic.nodes().kind(declaration) {
            AstKind::Function(f) => self.function_at(f.span),
            AstKind::VariableDeclarator(d) => match d.init.as_ref().map(Expression::get_inner_expression) {
                Some(Expression::FunctionExpression(f)) => self.function_at(f.span),
                Some(Expression::ArrowFunctionExpression(f)) => self.function_at(f.span),
                _ => Value::Local,
            },
            _ => Value::Local,
        }
    }

    /// `var api = { … }`, for `module.exports = api`.
    fn declared_object(&self, id: &IdentifierReference) -> Option<&'c ObjectExpression<'a>> {
        let declaration = self.cx.semantic.scoping().symbol_declaration(self.symbol(id)?);
        let AstKind::VariableDeclarator(d) = self.cx.semantic.nodes().kind(declaration) else { return None };
        match d.init.as_ref()?.get_inner_expression() {
            Expression::ObjectExpression(object) if !object.properties.is_empty() => Some(object),
            _ => None,
        }
    }

    fn symbol(&self, id: &IdentifierReference) -> Option<SymbolId> {
        self.cx.semantic.scoping().get_reference(id.reference_id.get()?).symbol_id()
    }

    fn function_at(&self, span: Span) -> Value {
        let i = self.functions.partition_point(|f| f.span.start < span.start);
        let at = self.functions.get(i).filter(|f| f.span.start == span.start && f.span.end == span.end).map(|_| i);
        at.map_or(Value::Local, Value::Function)
    }

    /// Records export `name`; a later assignment replaces an earlier one, as at run time.
    fn add(&mut self, name: &str, value: Value, span: Span) {
        if self.exports.iter().any(|e| e.name == name) && !matches!(value, Value::Nothing) {
            for f in &mut *self.functions {
                f.exported_as.retain(|n| n != name);
            }
        }
        let source = match value {
            Value::Nothing => return,
            Value::Function(index) => {
                self.functions[index].exported_as.push(name.to_string());
                ExportSource::Local { used_locally: false }
            }
            Value::Import(import, imported) if imported == "*" => ExportSource::Namespace { import },
            Value::Import(import, imported) => ExportSource::Reexport { import, name: imported },
            Value::Local => ExportSource::Local { used_locally: false },
        };
        self.exports.retain(|e| e.name != name);
        self.exports.push(Export {
            name: name.to_string(),
            type_only: false,
            span: self.cx.span(span.start, span.end),
            anchor: String::new(),
            content: 0,
            source,
            decorators: Vec::new(),
        });
    }
}

/// `Object.keys` for `("Object", "keys")`.
fn callee_is(cx: &Cx, callee: &Expression, object: &str, property: &str) -> bool {
    matches!(callee.get_inner_expression(), Expression::StaticMemberExpression(m)
        if m.property.name == property && matches!(m.object.get_inner_expression(), Expression::Identifier(o) if o.name == object && is_global(cx,o)))
}

/// What a property descriptor exports: its `value`, or what its `get` returns in a body of one `return`.
fn descriptor_value<'b, 'a>(descriptor: &'b ObjectExpression<'a>) -> Option<&'b Expression<'a>> {
    descriptor.properties.iter().find_map(|property| {
        let ObjectPropertyKind::ObjectProperty(p) = property else { return None };
        match (local::key_name(&p.key)?, p.value.get_inner_expression()) {
            ("value", value) => Some(value),
            ("get", Expression::ArrowFunctionExpression(arrow)) => {
                arrow.get_expression().or_else(|| returned(&arrow.get_function_body()?.statements))
            }
            ("get", Expression::FunctionExpression(f)) => returned(&f.body.as_ref()?.statements),
            _ => None,
        }
    })
}

fn returned<'b, 'a>(statements: &'b [Statement<'a>]) -> Option<&'b Expression<'a>> {
    match statements {
        [Statement::ReturnStatement(r)] => r.argument.as_ref(),
        _ => None,
    }
}
/// Static bootstrap values. Object identity matters when a factory replaces module.exports.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Binding {
    #[default]
    Unknown,
    Object(usize),
    Function(usize),
    Key(String),
    Import(usize, String),
}

#[derive(Default)]
struct Bootstrap {
    bindings: BTreeMap<SymbolId, Binding>,
    exported: BTreeMap<String, Binding>,
    objects: Vec<BTreeMap<String, Binding>>,
    active: BTreeSet<(usize, Vec<Binding>)>,
    factories: BTreeSet<usize>,
    initializers: BTreeSet<usize>,
}

impl Bootstrap {
    fn object(&mut self) -> Binding {
        self.objects.push(BTreeMap::new());
        Binding::Object(self.objects.len() - 1)
    }

    fn get(&self, value: &Binding, key: &str) -> Binding {
        match value {
            Binding::Object(id) => self.objects[*id].get(key).cloned().unwrap_or_default(),
            Binding::Import(i, name) if name == "*" => Binding::Import(*i, key.into()),
            _ => Binding::Unknown,
        }
    }

    fn set(&mut self, value: &Binding, key: String, field: Binding) {
        if let Binding::Object(id) = value {
            self.objects[*id].insert(key, field);
        }
    }

    fn function(&self, module: &CommonJs, span: Span) -> Binding {
        match module.function_at(span) {
            Value::Function(index) => Binding::Function(index),
            _ => Binding::Unknown,
        }
    }

    fn statements<'c, 'a>(&mut self, module: &CommonJs<'c, '_, 'a>, body: &'c [Statement<'a>]) -> Binding {
        for statement in body {
            let variables = match statement {
                Statement::VariableDeclaration(v) => Some(v),
                Statement::ExportDeclaration(d) => match &d.declaration {
                    oxc_ast::ast::Declaration::VariableDeclaration(v) => Some(v),
                    _ => None,
                },
                _ => None,
            };
            if let Some(v) = variables {
                for d in &v.declarations {
                    if let Some(symbol) = d.id.get_binding_identifier().and_then(|id| id.symbol_id.get())
                        && let Some(init) = &d.init
                    {
                        let value = self.eval(module, init);
                        for name in module.cx.index().exported(symbol) {
                            self.exported.insert(name.clone(), value.clone());
                        }
                        self.bindings.insert(symbol, value);
                    }
                }
                continue;
            }
            match statement {
                Statement::ExpressionStatement(s) => {
                    self.eval(module, &s.expression);
                }
                Statement::ReturnStatement(r) => return r.argument.as_ref().map(|arg| self.eval(module, arg)).unwrap_or_default(),
                Statement::BlockStatement(b) => {
                    self.statements(module, &b.body);
                }
                _ => {}
            }
        }
        Binding::Unknown
    }

    fn invoke<'c, 'a>(&mut self, module: &CommonJs<'c, '_, 'a>, callee: Binding, args: Vec<Binding>) -> Binding {
        let Binding::Function(index) = callee else { return Binding::Unknown };
        let node = module.cx.index().functions()[index];
        let (params, body, expr) = match module.cx.semantic.nodes().kind(node) {
            AstKind::Function(f) => (&f.params, f.body.as_deref(), None),
            AstKind::ArrowFunctionExpression(f) => (&f.params, f.get_function_body(), f.get_expression()),
            _ => return Binding::Unknown,
        };
        // A recursive loader can visit another static module id. Fresh object arguments cannot distinguish recursion.
        let key = (index, args.iter().map(|arg| if matches!(arg, Binding::Key(_)) { arg.clone() } else { Binding::Unknown }).collect());
        if !self.active.insert(key.clone()) {
            return Binding::Unknown;
        }
        self.initializers.insert(index);
        let mut saved = Vec::new();
        for (i, p) in params.items.iter().enumerate() {
            if let Some(id) = p.pattern.get_binding_identifier().and_then(|p| p.symbol_id.get()) {
                saved.push((id, self.bindings.insert(id, args.get(i).cloned().unwrap_or_default())));
            }
        }
        let result = if let Some(e) = expr {
            self.eval(module, e)
        } else if let Some(body) = body {
            self.statements(module, &body.statements)
        } else {
            Binding::Unknown
        };
        for (id, value) in saved {
            if let Some(v) = value {
                self.bindings.insert(id, v);
            } else {
                self.bindings.remove(&id);
            }
        }
        self.active.remove(&key);
        result
    }

    fn eval<'c, 'a>(&mut self, module: &CommonJs<'c, '_, 'a>, e: &'c Expression<'a>) -> Binding {
        let e = e.get_inner_expression();
        match e {
            Expression::Identifier(id) => {
                if let Some(symbol) = module.symbol(id)
                    && let Some(value) = self.bindings.get(&symbol)
                {
                    return value.clone();
                }
                if is_global(module.cx, id) {
                    match id.name.as_str() {
                        "module" => return Binding::Object(0),
                        "exports" => return Binding::Object(1),
                        _ => {}
                    }
                }
                match module.value_of_identifier(id) {
                    Value::Function(index) => Binding::Function(index),
                    Value::Import(i, name) => Binding::Import(i, name),
                    _ => Binding::Unknown,
                }
            }
            Expression::FunctionExpression(_) | Expression::ArrowFunctionExpression(_) => self.function(module, e.span()),
            Expression::StringLiteral(lit) => lit.value.as_str().map_or(Binding::Unknown, |s| Binding::Key(s.into())),
            Expression::NumericLiteral(lit) => Binding::Key(lit.value.to_string()),
            Expression::SequenceExpression(s) => s.expressions.iter().fold(Binding::Unknown, |_, e| self.eval(module, e)),
            Expression::UnaryExpression(u) => {
                self.eval(module, &u.argument);
                Binding::Unknown
            }
            Expression::ObjectExpression(o) => {
                let object = self.object();
                for property in &o.properties {
                    let (key, value) = match property {
                        ObjectPropertyKind::ObjectProperty(p) => (&p.key, self.eval(module, &p.value)),
                        ObjectPropertyKind::MethodProperty(p) => {
                            let f = self.function(module, p.value.span);
                            let value = if p.kind == oxc_ast::ast::ObjectMethodKind::Get { self.invoke(module, f, vec![]) } else { f };
                            (&p.key, value)
                        }
                        ObjectPropertyKind::SpreadProperty(p) => {
                            if let Binding::Object(id) = self.eval(module, &p.argument) {
                                for (key, value) in self.objects[id].clone() {
                                    self.set(&object, key, value);
                                }
                            }
                            continue;
                        }
                    };
                    if let Some(name) = key.static_name()
                        && let Some(name) = name.as_str()
                    {
                        self.set(&object, name.to_string(), value);
                    }
                }
                object
            }
            Expression::ArrayExpression(a) => {
                let object = self.object();
                for (i, element) in a.elements.iter().enumerate() {
                    if let Some(e) = element.as_expression() {
                        let value = self.eval(module, e);
                        self.set(&object, i.to_string(), value);
                    }
                }
                object
            }
            Expression::StaticMemberExpression(m) => {
                let object = self.eval(module, &m.object);
                self.get(&object, m.property.name.as_str())
            }
            Expression::ComputedMemberExpression(m) => {
                let object = self.eval(module, &m.object);
                let Binding::Key(key) = self.eval(module, &m.expression) else { return Binding::Unknown };
                self.get(&object, &key)
            }
            Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
                let value = self.eval(module, &a.right);
                if let Some(m) = a.left.as_member_expression() {
                    let target = self.eval(module, m.object());
                    if let Some(key) = m.static_property_name()
                        && let Some(key) = key.as_str()
                    {
                        self.set(&target, key.to_string(), value.clone());
                    }
                } else if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                    && let Some(symbol) = module.symbol(id)
                {
                    self.bindings.insert(symbol, value.clone());
                }
                value
            }
            Expression::CallExpression(call) => {
                if let Some(i) = require_call(module.cx, module.imports, call) {
                    return Binding::Import(i, "*".into());
                }
                let callee = self.eval(module, &call.callee);
                // A computed call into a statically selected table invokes one factory. Creating
                // the other closures doesn't run their imports. A dynamic key keeps all candidates.
                if let Expression::ComputedMemberExpression(m) = call.callee.get_inner_expression()
                    && matches!(callee, Binding::Function(_))
                    && let Expression::Identifier(id) = m.object.get_inner_expression()
                    && let Some(Binding::Object(table)) = module.symbol(id).and_then(|s| self.bindings.get(&s))
                {
                    for binding in self.objects[*table].values() {
                        if let Binding::Function(index) = binding {
                            self.factories.insert(*index);
                        }
                    }
                }
                let args: Vec<_> =
                    call.arguments.iter().map(|a| a.as_expression().map(|e| self.eval(module, e)).unwrap_or_default()).collect();
                if callee_is(module.cx, &call.callee, "Object", "defineProperty")
                    && let [target, Binding::Key(name), descriptor, ..] = args.as_slice()
                {
                    let value = match self.get(descriptor, "get") {
                        f @ Binding::Function(_) => self.invoke(module, f, vec![]),
                        _ => self.get(descriptor, "value"),
                    };
                    self.set(target, name.clone(), value);
                    return target.clone();
                }
                self.invoke(module, callee, args)
            }
            _ => Binding::Unknown,
        }
    }
}
