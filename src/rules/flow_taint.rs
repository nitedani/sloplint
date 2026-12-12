//! Engine 2, taint: where text from a request, a URL, a file or storage reaches a sink of a context
//! that needs it escaped. W23 fills the domain; each rule reports its `FlowKind`.

use super::{Rule, Run, flow_rule};
use crate::finding::Finding;
use crate::flow::taint::{self, Upgrade};
use crate::front::local::{command_injection, prototype_pollution_key, raw_sql, unsafe_html_sink};
use crate::front::typecheck::IMPLIED_EVAL;
use crate::model::{FlowKind, Program, Trace};
use std::collections::BTreeSet;

flow_rule!(
    UNESCAPED_TEMPLATE_CONTEXT,
    "unescaped-template-context",
    UnescapedTemplateContext,
    P1,
    Correctness,
    Local,
    "`<script>${JSON.stringify(data)}</script>`, an attribute or a URL attribute of built HTML with a value its context does not escape: a `</script>` in the value ends the script",
    "escape for the context: replace `<` in script data, quote and escape attributes, check URL schemes"
);

flow_rule!(
    URL_AUTHORITY_INJECTION,
    "url-authority-injection",
    UrlAuthorityInjection,
    P2,
    Correctness,
    Local,
    "`origin + path` or `` `${base}${path}` `` where `path` is not proved to start with `/`: a value like `@evil.example` changes the host",
    "build the URL with `new URL(path, origin)`, or check that `path` starts with `/`"
);

flow_rule!(
    REQUEST_FORGERY,
    "request-forgery",
    RequestForgery,
    P1,
    Correctness,
    Local,
    "A server-side `fetch` whose host comes from a request or a URL parameter: the caller picks which server this one calls",
    "pick the host from a fixed list, and pass only the path from the request"
);

flow_rule!(
    INCOMPLETE_URL_HOST_CHECK,
    "incomplete-url-host-check",
    IncompleteUrlHostCheck,
    P2,
    Correctness,
    Local,
    "`url.includes('example.com')`, `startsWith('https://example.com')` without the trailing `/`, or `endsWith('example.com')` without the leading `.`, guarding a redirect or a fetch",
    "parse the URL and compare `new URL(url).host` with the allowed hosts"
);

flow_rule!(
    PATH_TRAVERSAL_FS_SINK,
    "path-traversal-fs-sink",
    PathTraversalFsSink,
    P1,
    Correctness,
    Local,
    "A file-system call given a path built from a request or a URL with no `basename` or containment check: `../` reads outside the directory",
    "resolve the path and check that it stays inside the directory, or keep only `path.basename(name)`"
);

flow_rule!(
    PREFIX_CONTAINMENT_WITHOUT_BOUNDARY,
    "prefix-containment-without-boundary",
    PrefixContainmentWithoutBoundary,
    P3,
    Correctness,
    Local,
    "`file.startsWith(dir)` as a containment check where `dir` has no trailing separator: `/data-other` passes a check for `/data`",
    "compare against `dir + path.sep`, or use `path.relative` and reject `..`"
);

flow_rule!(
    UNSAFE_DYNAMIC_REGEXP,
    "unsafe-dynamic-regexp",
    UnsafeDynamicRegexp,
    P2,
    Correctness,
    Local,
    "`new RegExp(input)` with text from a request, a URL or a file that no escaper passed: the text runs as a pattern",
    "escape the text first (`input.replace(/[.*+?^${}()|[\\]\\\\]/g, '\\\\$&')`), or match it as a string"
);

flow_rule!(
    GLOB_PATTERN_INJECTION,
    "glob-pattern-injection",
    GlobPatternInjection,
    P3,
    Correctness,
    Local,
    "A glob or pattern-matching call given a path from input: `*` and `**` in the path match files the caller did not name",
    "escape the glob characters, or match the path as a literal"
);

/// Also carries Engine 2's findings for the five rules it upgrades: the registry gives each rule one
/// run, and theirs read one file's syntax, so what reaches their sinks through variables and calls
/// comes from here.
pub static EVAL_OR_SCRIPT_URL: Rule = Rule {
    id: "eval-or-script-url",
    summary: "`eval`, `new Function` or a script string reached by text from a request, a URL, a file or storage, or a literal `javascript:` URL in `href` or `src`",
    help: "parse the data (`JSON.parse`), call the function by name, or use an event handler",
    profile: None,
    priority: super::Priority::P1,
    category: super::Category::Correctness,
    lane: super::Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Findings(eval_or_script_url),
    rewitness: None,
};

fn eval_or_script_url(program: &Program, findings: &[Finding], out: &mut Vec<Finding>) {
    crate::flow::report::emit(program, FlowKind::EvalOrScriptUrl, &EVAL_OR_SCRIPT_URL, out);
    upgraded(program, findings, out);
}

/// The upgraded rules' findings that their own checks did not already report on the same line.
fn upgraded(program: &Program, findings: &[Finding], out: &mut Vec<Finding>) {
    let reported: BTreeSet<(&str, &str, u32)> = findings.iter().map(|f| (f.rule.name(), f.path.as_str(), f.span.line)).collect();
    // A merge the rule's own check reported once is one finding, wherever else its key is written.
    let merges: BTreeSet<(&str, &str)> = findings
        .iter()
        .filter(|f| f.rule.name() == prototype_pollution_key::RULE.id)
        .map(|f| (f.path.as_str(), f.anchor.as_str()))
        .collect();
    for found in taint::analyze(program).upgraded {
        let rule = match found.rule {
            Upgrade::CommandInjection => &command_injection::RULE,
            Upgrade::UnsafeHtmlSink => &unsafe_html_sink::RULE,
            Upgrade::PrototypePollutionKey => &prototype_pollution_key::RULE,
            Upgrade::RawSql => &raw_sql::RULE,
            Upgrade::ImpliedEval => &IMPLIED_EVAL,
        };
        let path = program.function_path(found.function);
        if reported.contains(&(rule.id, path.as_str(), found.span.line))
            || (found.rule == Upgrade::RawSql && raw_sql::reasoned(program, path, found.span.line))
        {
            continue;
        }
        let function = program.function(found.function);
        if found.rule == Upgrade::PrototypePollutionKey && merges.contains(&(path.as_str(), function.anchor.as_str())) {
            continue;
        }
        let mut finding = Finding::new(rule, path, found.span, &function.anchor, &found.message, found.message.clone());
        finding.trace = found.trace.steps.into_iter().take(Trace::MAX_STEPS).collect();
        out.push(finding);
    }
}

flow_rule!(
    UNVALIDATED_POSTMESSAGE_ORIGIN,
    "unvalidated-postmessage-origin",
    UnvalidatedPostmessageOrigin,
    P2,
    Correctness,
    Local,
    "A `message` listener that reads `event.data` with no check of `event.origin`, or `postMessage(data, '*')` to `parent`, `top` or `opener`",
    "check `event.origin` against the expected origin, and post to that origin, not `'*'`"
);

flow_rule!(
    TIMING_UNSAFE_SECRET_COMPARE,
    "timing-unsafe-secret-compare",
    TimingUnsafeSecretCompare,
    P2,
    Correctness,
    Local,
    "`token === expected` on a secret: the comparison returns at the first differing byte, so its timing leaks the secret",
    "compare with `crypto.timingSafeEqual` on equal-length buffers"
);

flow_rule!(
    WEAK_CRYPTO,
    "weak-crypto",
    WeakCrypto,
    P1,
    Correctness,
    Local,
    "An ECB cipher, a constant IV, `algorithms: ['none']`, a JWT decoded and used without verify, or `Math.random()` used for a key, an IV, a salt or a session token",
    "use an authenticated mode with a random IV, verify tokens, and take randomness from `crypto.getRandomValues`"
);
