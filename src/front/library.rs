//! One `node_modules` file, read for the flow engines: its imports, its ES and CommonJS exports and
//! its functions, lowered. Nothing here is linted, and a minified file is never parsed.

use super::extract::{self, ImportBindings};
use super::local::{self, Cx, LineIndex};
use super::{FilePolicy, flow, functions};
use crate::config::Policy;
use crate::model::{Export, ExportSource, FileFacts, FileKind, Function, Import, ImportKind, JsxRuntime, NameUses, RepoPath, Seams};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, AssignmentOperator, AssignmentTarget, BindingPattern, CallExpression, Expression, IdentifierReference, ObjectExpression,
    ObjectPropertyKind, Statement,
};
use oxc_resolver::{ResolveOptions, Resolver};
use oxc_semantic::{SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, Span};
use std::path::{Path, PathBuf};

/// A line longer than this, or a mean line length over `MINIFIED_MEAN`, marks a minified bundle.
const MINIFIED_LINE: usize = 20_000;
const MINIFIED_MEAN: usize = 400;
const CODE_EXTENSIONS: &[&str] = &["js", "mjs", "cjs", "jsx"];

/// Resolution on the real file system, for package files: the conditions and fields that lead to
/// code, never to declarations.
pub struct Disk(Resolver);

impl Disk {
    pub fn new() -> Self {
        let strings = |s: &[&str]| s.iter().map(|s| s.to_string()).collect();
        Disk(Resolver::new(ResolveOptions {
            condition_names: strings(&["import", "module", "default", "require"]),
            main_fields: strings(&["module", "main"]),
            extensions: strings(&[".js", ".mjs", ".cjs", ".jsx", ".json"]),
            builtin_modules: true,
            ..ResolveOptions::default()
        }))
    }

    /// The canonical path of the code file `specifier` names from directory `from`; `None` for a
    /// built-in, a file that is not JavaScript, or nothing.
    pub fn resolve(&self, from: &Path, specifier: &str) -> Option<PathBuf> {
        let path = self.0.resolve(from, specifier).ok()?.into_path_buf();
        path.extension().and_then(|e| e.to_str()).is_some_and(|e| CODE_EXTENSIONS.contains(&e)).then_some(path)
    }
}

/// A bundle whose lines are too long for a bounded lowering to read well.
pub fn is_minified(text: &str) -> bool {
    let lines = text.lines().count().max(1);
    text.len() / lines > MINIFIED_MEAN || text.lines().any(|l| l.len() > MINIFIED_LINE)
}

/// The facts of one library file, or `None` when the parser rejects it: what linking and the flow
/// engines read (imports, exports, functions and their bodies), nothing else.
pub fn facts(path: &RepoPath, text: &str, policy: &Policy) -> Option<FileFacts> {
    let allocator = Allocator::default();
    let parsed = super::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let lines = LineIndex::new(text);
    let semantic = SemanticBuilder::new().with_build_nodes(true).with_cfg(true).build(&parsed.program).semantic;
    let file = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, policy };
    let cx = Cx::new(&semantic, path, &lines, FileKind::Source, &file);
    let mut module = extract::module(&cx);
    let required = requires(&cx, &module.imports);
    module.bindings.extend(required);
    let mut functions = functions::functions(&cx, &module.bindings);
    let commonjs = CommonJs::read(&cx, &module.bindings, &module.imports, &mut functions);
    let (exports, stars) = (commonjs.exports, commonjs.stars);
    module.exports.extend(exports);
    module.stars.extend(stars);
    let lowered = flow::lower(&cx, &functions, &module.bindings);
    Some(FileFacts {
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
        flows: lowered.flows,
        atoms: lowered.atoms,
        regexes: lowered.regexes,
        pending: Vec::new(),
        oracle_types: Default::default(),
        imported_sites: Vec::new(),
        type_exposers: Vec::new(),
        references: Default::default(),
        lines: (0, 0),
        rewrites: Default::default(),
    })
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
    out
}

/// The import of `require('lit')`, directly or as the only argument of an interop helper's call.
fn required(cx: &Cx, imports: &[Import], e: &Expression) -> Option<usize> {
    let Expression::CallExpression(call) = e.get_inner_expression() else { return None };
    require_call(cx, imports, call).or_else(|| match call.arguments.as_slice() {
        [Argument::CallExpression(inner)] => require_call(cx, imports, inner),
        _ => None,
    })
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
}

impl<'c, 's, 'a> CommonJs<'c, 's, 'a> {
    fn read(cx: &'c Cx<'s, 'a>, bindings: &'c ImportBindings, imports: &'c [Import], functions: &'c mut Vec<Function>) -> Self {
        let mut out = CommonJs { cx, bindings, imports, functions, exports: Vec::new(), stars: Vec::new(), getters: Vec::new() };
        for statement in &cx.semantic.nodes().program().body {
            if let Statement::ExpressionStatement(s) = statement {
                out.expression(&s.expression);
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
        for target in targets {
            match self.target(target) {
                Some(Some(name)) => {
                    let found = self.value(value);
                    self.add(name, found, value.span());
                }
                Some(None) => self.whole(value),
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
            Expression::Identifier(id) => id.name == "exports" && is_global(self.cx, id),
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
        if callee_is(&call.callee, "Object", "defineProperty") {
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
            && callee_is(&keys.callee, "Object", "keys")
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
        let at = self.functions.iter().position(|f| f.span.start == span.start && f.span.end == span.end);
        at.map_or(Value::Local, Value::Function)
    }

    /// Records export `name`; a later assignment replaces an earlier one, as at run time.
    fn add(&mut self, name: &str, value: Value, span: Span) {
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
fn callee_is(callee: &Expression, object: &str, property: &str) -> bool {
    matches!(callee.get_inner_expression(), Expression::StaticMemberExpression(m)
        if m.property.name == property && matches!(m.object.get_inner_expression(), Expression::Identifier(o) if o.name == object))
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
