//! Pack C's rules that need the linked modules: imports, exports and package manifests. W28 writes
//! them.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static TYPE_ONLY_IMPORT_EXPORT_LEAK: Rule = Rule {
    id: "type-only-import-export-leak",
    summary: "An import or export of types only, written as a value import, where the value import loads a module inside a cycle or a module with load-time effects",
    help: "write it as `import type` or `export type`",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

pub static SELF_IMPORT: Rule = Rule {
    id: "self-import",
    summary: "A module importing itself",
    help: "import from the module that defines the name, or use the local binding",
    profile: None,
    priority: Priority::P1,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

pub static MISSING_OR_INVALID_NAMED_IMPORT: Rule = Rule {
    id: "missing-or-invalid-named-import",
    summary: "An import of a name the target module does not export, in a file the checker does not check: the binding is `undefined`",
    help: "import a name the module exports",
    profile: None,
    priority: Priority::P1,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

pub static UNDECLARED_PACKAGE_DEPENDENCY: Rule = Rule {
    id: "undeclared-package-dependency",
    summary: "An import of a package the importing package's `package.json` does not list: it works only while another package installs it",
    help: "add the package to `dependencies`",
    profile: None,
    priority: Priority::P1,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

pub static MUTABLE_ESM_EXPORT: Rule = Rule {
    id: "mutable-esm-export",
    summary: "An exported `let` that the module reassigns after load while an importer copied it at load: the copy keeps the old value",
    help: "export a getter or an object whose fields change",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
