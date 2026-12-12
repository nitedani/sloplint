use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{FileId, ImportKind, Program, Resolution};

pub static RULE: Rule = Rule {
    id: "internal-mock",
    summary: "A test that mocks a module of this repository, so the code it claims to test never runs",
    help: "test the real module, or pass the dependency in and give the test a fake",
    profile: None,
    priority: Priority::P3,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (facts, resolutions) in program.files.iter().zip(&program.resolutions) {
        for (import, resolution) in facts.imports.iter().zip(resolutions) {
            if import.kind == ImportKind::Mock
                && let Resolution::File(target) = resolution
                && let Some(file) = program.file(target)
                && !boundary(program, file)
            {
                let message = format!("`{}` is a module of this repository; mocking it replaces the code under test", import.specifier);
                out.push(Finding::new(&RULE, &facts.path, import.span, &import.anchor, &import.specifier, message));
            }
        }
    }
}

fn boundary(program: &Program, file: FileId) -> bool {
    let facts = &program.files[file];
    facts.path.as_str().split(['/', '.', '-', '_']).any(|part| matches!(part, "rpc" | "api" | "client"))
        || facts.imports.iter().zip(&program.resolutions[file]).any(|(import, resolution)| {
            !import.type_only
                && import.kind != ImportKind::Mock
                && *resolution == Resolution::Builtin
                && matches!(
                    import.specifier.trim_start_matches("node:").split('/').next(),
                    Some(
                        "http"
                            | "https"
                            | "http2"
                            | "net"
                            | "tls"
                            | "dgram"
                            | "dns"
                            | "child_process"
                            | "cluster"
                            | "worker_threads"
                            | "process"
                    )
                )
        })
}
