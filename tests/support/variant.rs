//! Exercise the same operation inline and across TypeScript module boundaries.
use crate::support::{json, rules, write};

pub struct Variants<'a> {
    pub inline: &'a str,
    pub alpha_renamed: &'a str,
    pub helper_name: &'a str,
    pub helper: &'a str,
    pub caller: &'a str,
    pub hardened: &'a str,
}

fn scan(label: &str, files: &[(&str, &str)]) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    for (path, source) in files {
        write(dir.path(), path, source);
    }
    let (exit, report) = json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(exit, 0, "{label}: {report}");
    rules(&report)
}

/// Require a default CLI finding in every layout and a clean hardened control.
pub fn assert_variant_survival(rule_id: &str, variants: Variants<'_>) {
    let Variants { inline, alpha_renamed, helper_name, helper, caller, hardened } = variants;
    let check = |label, files: &[(&str, &str)]| {
        let found = scan(label, files);
        assert!(found.iter().any(|id| id == rule_id), "{label}: missing {rule_id}, got {found:?}");
    };

    check("Inline", &[("src/main.ts", inline)]);
    check("AlphaRenamed", &[("lib/entry.ts", alpha_renamed)]);
    check("LocalHelper", &[("src/main.ts", &format!("{helper}\n{caller}"))]);

    let module = format!("{helper}\nexport {{ {helper_name} }}");
    let direct = format!("import {{ {helper_name} }} from './helper.js'\n{caller}");
    check("CrossFileHelper", &[("src/main.ts", &direct), ("src/helper.ts", &module)]);

    let barrel = format!("export {{ {helper_name} as forwarded }} from './helper.js'");
    let indirect = format!("import {{ forwarded as {helper_name} }} from './barrel.js'\n{caller}");
    check("BarrelReexport", &[("src/main.ts", &indirect), ("src/helper.ts", &module), ("src/barrel.ts", &barrel)]);

    let found = scan("Hardened", &[("src/main.ts", hardened)]);
    assert!(found.is_empty(), "Hardened: unexpected findings {found:?}");
}
