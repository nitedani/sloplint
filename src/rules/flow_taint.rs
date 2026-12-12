//! Engine 2, taint: where text from a request, a URL, a file or storage reaches a sink of a context
//! that needs it escaped. W23 fills the domain; each rule reports its `FlowKind`.

use super::flow_rule;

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

flow_rule!(
    EVAL_OR_SCRIPT_URL,
    "eval-or-script-url",
    EvalOrScriptUrl,
    P1,
    Correctness,
    Local,
    "`eval`, `new Function` or a script string reached by a value that is not a constant, or a literal `javascript:` URL in `href` or `src`",
    "parse the data (`JSON.parse`), call the function by name, or use an event handler"
);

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
