use super::phantom_option_member::{has, uses};
use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{FileId, FileKind, Program};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "write-only-field",
    summary: "A type member the code writes and never reads",
    help: "remove the member and its writes, or read it where it was meant to be used",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// A member of a closed type whose name some file writes and no file reads or quotes. A unit that
/// serializes what it builds reads it (`front/names.rs`).
fn run(program: &Program, out: &mut Vec<Finding>) {
    let seen: BTreeSet<&str> = program.files.iter().flat_map(|f| f.names.read.iter().chain(&f.names.quoted)).map(String::as_str).collect();
    for &(file, index) in &program.frontier.closed_types {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        let decl = &facts.types[index];
        let text = program.snapshot.text(&facts.path).map_or("", AsRef::as_ref);
        let body = text.get(decl.span.start as usize..decl.span.end as usize).unwrap_or("");
        if decl.extends.iter().any(|e| e.name == "Record") || indexed(body) {
            continue;
        }
        for field in decl.fields.iter().filter(|f| !seen.contains(f.name.as_str())) {
            let writers: Vec<FileId> = (0..program.files.len()).filter(|&f| has(&program.files[f].names.written, &field.name)).collect();
            if writers.is_empty() {
                continue;
            }
            let message = format!("`{}.{}` is written and never read", decl.name, field.name);
            let subject = format!("{}.{}", decl.name, field.name);
            let mut finding = Finding::new(&RULE, &facts.path, field.span, &decl.anchor, &subject, message);
            finding.measure = writers.len() as u32;
            finding.witness = uses(program, &writers, (file, decl), &field.name, "written here");
            out.push(finding);
        }
    }
}

/// The declaration's body has an index signature, `[key: string]: T`, or a computed key: its
/// members are reached by keys the code computes.
fn indexed(declaration: &str) -> bool {
    let bytes = declaration.as_bytes();
    let (mut depth, mut i, mut member_start) = (0usize, 0, false);
    while i < bytes.len() {
        let rest = &declaration[i..];
        match bytes[i] {
            b'/' if rest.starts_with("//") => i += rest.find('\n').unwrap_or(rest.len()),
            b'/' if rest.starts_with("/*") => i += rest.find("*/").map_or(rest.len(), |end| end + 2),
            quote @ (b'\'' | b'"' | b'`') => {
                let mut end = i + 1;
                while end < bytes.len() && bytes[end] != quote {
                    end += if bytes[end] == b'\\' { 2 } else { 1 };
                }
                i = end + 1;
                member_start = false;
            }
            b'[' if depth == 1 && member_start => return true,
            open @ (b'{' | b'(' | b'[') => {
                depth += 1;
                member_start = open == b'{' && depth == 1;
                i += 1;
            }
            b'}' | b')' | b']' => {
                depth = depth.saturating_sub(1);
                member_start = false;
                i += 1;
            }
            b';' | b',' | b'\n' if depth == 1 => {
                member_start = true;
                i += 1;
            }
            c if c.is_ascii_whitespace() => i += 1,
            _ if member_start && rest.starts_with("readonly ") => i += "readonly ".len(),
            _ => {
                member_start = false;
                i += 1;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::super::phantom_option_member::tests::{open_type, program, report};
    use super::indexed;

    const ROWS: &str = "export interface Row { id: string; asOf?: number }\n\
        export function rows(at: number): Row[] {\n  return [{ id: 'a', ...(at ? { asOf: at } : {}) }]\n}\n\
        export function ids() { return rows(1).map(r => r.id) }\n";

    fn found(files: &[(&str, &str)]) -> Vec<String> {
        report(&program(files), super::run)
    }

    #[test]
    fn reports_a_member_written_and_never_read() {
        assert_eq!(found(&[("src/rows.ts", ROWS)]), ["src/rows.ts:1 `Row.asOf` is written and never read"]);
        let stamp = "import type { Row } from './rows'\nexport function stamp(row: Row) {\n  row.asOf = Date.now()\n}\n";
        let program = program(&[("src/rows.ts", ROWS), ("src/a.ts", stamp)]);
        let mut out = Vec::new();
        super::run(&program, &mut out);
        let witness: Vec<String> = out[0].witness.iter().map(|w| format!("{}:{} {}", w.path, w.span.line, w.note)).collect();
        // The declaring file first: its writes are the likeliest to be of this type.
        assert_eq!(witness, ["src/rows.ts:3 written here", "src/a.ts:3 written here"]);
        assert_eq!(out[0].measure, 2);
    }

    #[test]
    fn a_read_or_a_quote_anywhere_keeps_the_member() {
        for (path, text) in [
            ("src/view.ts", "import { rows } from './rows'\nexport const latest = () => rows(1).map(r => r.asOf)\n"),
            ("src/view.ts", "import { rows } from './rows'\nexport const latest = () => rows(1).map(({ asOf }) => asOf)\n"),
            ("src/view.ts", "import type { Row } from './rows'\nexport type Bare = Omit<Row, 'asOf'>\n"),
            (
                "src/view.test.ts",
                "import { test, expect } from 'vitest'\nimport { rows } from './rows'\ntest('at', () => expect(rows(1)[0]!.asOf).toBe(1))\n",
            ),
        ] {
            assert_eq!(found(&[("src/rows.ts", ROWS), (path, text)]), Vec::<String>::new(), "{text}");
        }
        assert_eq!(found(&[("src/rows.ts", &ROWS.replace("asOf?: number", "'asOf'?: number"))]), Vec::<String>::new());
    }

    #[test]
    fn skips_a_type_with_an_index_signature() {
        let indexed = ROWS.replace("{ id: string;", "{ [key: string]: unknown; id: string;");
        assert_eq!(found(&[("src/rows.ts", &indexed)]), Vec::<String>::new());
        let record = ROWS.replace("interface Row {", "interface Row extends Record<string, unknown> {");
        assert_eq!(found(&[("src/rows.ts", &record)]), Vec::<String>::new());
    }

    #[test]
    fn skips_a_member_the_function_that_builds_it_serializes() {
        for serialize in ["JSON.stringify(out)", "self.postMessage(out)", "Response.json(out)", "writeFileSync('rows.json', out)"] {
            let rows = format!(
                "import {{ writeFileSync }} from 'node:fs'\nexport interface Row {{ id: string; asOf?: number }}\n\
                 export function save(at: number) {{\n  const out: Row[] = [{{ id: 'a', asOf: at }}]\n  return {serialize}\n}}\n\
                 export const ids = (rows: Row[]) => rows.map(r => r.id)\n"
            );
            assert_eq!(found(&[("src/rows.ts", &rows)]), Vec::<String>::new(), "{serialize}");
        }
    }

    #[test]
    fn skips_an_open_type_and_one_a_test_file_declares() {
        let mut open = program(&[("src/rows.ts", ROWS)]);
        open_type(&mut open, "Row");
        assert_eq!(report(&open, super::run), Vec::<String>::new());
        let test = format!("import {{ test }} from 'vitest'\n{ROWS}test('ids', () => ids())\n");
        assert_eq!(found(&[("src/rows.test.ts", &test)]), Vec::<String>::new());
    }

    #[test]
    fn an_index_signature_is_a_bracket_where_a_member_starts() {
        assert!(indexed("interface A { [key: string]: number }"));
        assert!(indexed("interface A {\n  id: string\n  readonly [key: string]: unknown\n}"));
        assert!(indexed("type A = { a: 1, [Symbol.iterator](): void }"));
        assert!(!indexed(
            "interface A {\n  /** [see] the docs */\n  // [not] a member\n  a: string[]\n  b(): [number, string]\n  c: '[x'\n}"
        ));
        assert!(!indexed("interface A { a: { [key: string]: number } }"));
    }
}
