//! Pack E, text: characters and literals of a file.

use super::Cx;
use crate::finding::Finding;
use crate::rules::pack_rule;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    AssignmentExpression, CallExpression, Expression, JSXAttributeItem, JSXAttributeName, JSXAttributeValue, JSXElementName,
    JSXOpeningElement,
};
use oxc_semantic::NodeId;
use oxc_span::{GetSpan, Span};

pack_rule!(
    TROJAN_BIDI_OR_INVISIBLE_CHAR,
    "trojan-bidi-or-invisible-char",
    Text,
    P1,
    Integrity,
    Local,
    "A bidirectional control or an invisible character in source: the code a reviewer sees is not the code that runs",
    "remove the character, or write it as an escape"
);

pack_rule!(
    HARDCODED_SECRET,
    "hardcoded-secret",
    Text,
    P1,
    Integrity,
    Local,
    "A provider token in an exact known format (`ghp_…`, `AKIA…`, `sk_live_…`) or a PEM private key in source",
    "move the secret out of the repository and revoke the committed one"
);

pack_rule!(
    UNSAFE_IFRAME_SANDBOX,
    "unsafe-iframe-sandbox",
    Text,
    P1,
    Correctness,
    Local,
    "`<iframe sandbox=\"allow-scripts allow-same-origin\">`: together they let the framed page remove its own sandbox",
    "drop `allow-same-origin` or `allow-scripts`"
);

/// The pack's one walk over the file.
pub fn walk(cx: &Cx, out: &mut Vec<Finding>) {
    let mut literals = Vec::new();
    let mut generated = Vec::new();
    for node in cx.nodes() {
        match node.kind() {
            AstKind::StringLiteral(s) => literals.push(s.span),
            AstKind::TemplateElement(t) => literals.push(t.span),
            AstKind::CallExpression(call) if is_inline_snapshot(call) => generated.extend(call.arguments.iter().map(GetSpan::span)),
            AstKind::JSXText(t) => literals.push(t.span),
            AstKind::RegExpLiteral(r) => literals.push(r.span),
            AstKind::JSXOpeningElement(element) => iframe_element(cx, element, out),
            AstKind::CallExpression(call) => set_sandbox_attribute(cx, node.id(), call, out),
            AstKind::AssignmentExpression(assign) => assign_sandbox(cx, node.id(), assign, out),
            _ => {}
        }
    }
    if !cx.text().is_ascii() {
        invisible_characters(cx, &literals, &generated, out);
    }
    secrets(cx, out);
}

// ---- trojan-bidi-or-invisible-char ----

/// Where a character sits, which decides what it can hide there.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    Code,
    Literal,
    Comment,
}

/// Overrides, embeddings and isolates reorder what a reviewer sees, comments included (CVE-2021-42574).
fn is_bidi_control(c: char) -> bool {
    matches!(c, '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}')
}

/// Characters that render as nothing. Joiners, direction marks and soft hyphens shape the text of
/// literals and comments, so they count only in code.
fn is_invisible(c: char, place: Place) -> bool {
    match c {
        '\u{200B}' | '\u{2060}' | '\u{2061}'..='\u{2064}' | '\u{FEFF}' | '\u{180E}' | '\u{3164}' | '\u{115F}' | '\u{1160}' | '\u{FFA0}' => {
            place != Place::Comment
        }
        '\u{200C}' | '\u{200D}' | '\u{200E}' | '\u{200F}' | '\u{061C}' | '\u{00AD}' => place == Place::Code,
        _ => false,
    }
}

/// `toMatchInlineSnapshot(…)`: the runner writes its argument, characters included.
fn is_inline_snapshot(call: &CallExpression) -> bool {
    matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
        if matches!(m.property.name.as_str(), "toMatchInlineSnapshot" | "toThrowErrorMatchingInlineSnapshot"))
}

/// One finding per line holding such a character. In a literal an invisible character counts only
/// glued to a letter or digit, `'admin\u{200B}'`: alone, `'\u{200B}'`, or beside syntax,
/// `/^\u{FEFF}?/`, it is the value the code means.
fn invisible_characters(cx: &Cx, literals: &[Span], generated: &[Span], out: &mut Vec<Finding>) {
    let text = cx.text();
    let comments: Vec<Span> = cx.semantic.comments().iter().map(|c| c.span).collect();
    let inside = |spans: &[Span], at: u32| spans.iter().any(|s| s.start <= at && at < s.end);
    let glued = |at: usize, c: char| {
        text[..at].chars().next_back().is_some_and(char::is_alphanumeric)
            || text[at + c.len_utf8()..].chars().next().is_some_and(char::is_alphanumeric)
    };
    let mut last_line = None;
    for (at, c) in text.char_indices().filter(|&(at, c)| !c.is_ascii() && !(at == 0 && c == '\u{FEFF}')) {
        let place = match (inside(&comments, at as u32), inside(literals, at as u32)) {
            (true, _) => Place::Comment,
            (_, true) => Place::Literal,
            _ => Place::Code,
        };
        if !is_bidi_control(c) && !(is_invisible(c, place) && (place != Place::Literal || glued(at, c))) || inside(generated, at as u32) {
            continue;
        }
        let at = at as u32;
        let line = cx.span(at, at).line;
        if last_line.replace(line) == Some(line) {
            continue;
        }
        let code = format!("U+{:04X}", c as u32);
        let message = if is_bidi_control(c) {
            format!("`{code}` is a bidirectional control: this line shows its characters in another order than they run")
        } else {
            format!("`{code}` renders as nothing: this line holds a character no reviewer sees")
        };
        out.push(cx.text_finding(&TROJAN_BIDI_OR_INVISIBLE_CHAR, at, at + c.len_utf8() as u32, &code, message));
    }
}

// ---- hardcoded-secret ----

/// A provider's token format: a fixed prefix, then a body of one alphabet and a length in a range.
struct TokenFormat {
    provider: &'static str,
    prefix: &'static str,
    alphabet: fn(u8) -> bool,
    length: std::ops::RangeInclusive<usize>,
}

fn alphanumeric(b: u8) -> bool {
    b.is_ascii_alphanumeric()
}

fn upper_alphanumeric(b: u8) -> bool {
    b.is_ascii_uppercase() || b.is_ascii_digit()
}

fn word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn url_safe(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

const TOKENS: &[TokenFormat] = &[
    TokenFormat { provider: "GitHub", prefix: "ghp_", alphabet: alphanumeric, length: 36..=36 },
    TokenFormat { provider: "GitHub", prefix: "gho_", alphabet: alphanumeric, length: 36..=36 },
    TokenFormat { provider: "GitHub", prefix: "ghu_", alphabet: alphanumeric, length: 36..=36 },
    TokenFormat { provider: "GitHub", prefix: "ghs_", alphabet: alphanumeric, length: 36..=36 },
    TokenFormat { provider: "GitHub", prefix: "ghr_", alphabet: alphanumeric, length: 36..=36 },
    TokenFormat { provider: "GitHub", prefix: "github_pat_", alphabet: word, length: 82..=82 },
    TokenFormat { provider: "AWS", prefix: "AKIA", alphabet: upper_alphanumeric, length: 16..=16 },
    TokenFormat { provider: "AWS", prefix: "ASIA", alphabet: upper_alphanumeric, length: 16..=16 },
    TokenFormat { provider: "Stripe", prefix: "sk_live_", alphabet: alphanumeric, length: 24..=247 },
    TokenFormat { provider: "Stripe", prefix: "rk_live_", alphabet: alphanumeric, length: 24..=247 },
    TokenFormat { provider: "Slack", prefix: "xoxb-", alphabet: url_safe, length: 40..=255 },
    TokenFormat { provider: "Slack", prefix: "xoxp-", alphabet: url_safe, length: 40..=255 },
    TokenFormat { provider: "npm", prefix: "npm_", alphabet: alphanumeric, length: 36..=36 },
    TokenFormat { provider: "GitLab", prefix: "glpat-", alphabet: url_safe, length: 20..=20 },
    TokenFormat { provider: "Anthropic", prefix: "sk-ant-api03-", alphabet: url_safe, length: 90..=120 },
    TokenFormat { provider: "OpenAI", prefix: "sk-proj-", alphabet: url_safe, length: 100..=200 },
];

/// Words that mark a documentation sample or a test placeholder rather than an issued token.
const PLACEHOLDERS: &[&str] = &["example", "sample", "dummy", "fake", "test", "xxxx", "0000", "1234", "abcd", "your"];

/// An issued token is random: at least a third of its first 32 characters distinct, and no
/// placeholder word.
fn looks_issued(body: &str) -> bool {
    let lower = body.to_ascii_lowercase();
    let distinct = body.bytes().collect::<std::collections::BTreeSet<u8>>().len();
    distinct >= body.len().min(32) / 3 && !PLACEHOLDERS.iter().any(|p| lower.contains(p))
}

fn secrets(cx: &Cx, out: &mut Vec<Finding>) {
    let text = cx.text();
    let bytes = text.as_bytes();
    for format in TOKENS {
        for (at, _) in text.match_indices(format.prefix) {
            if at > 0 && url_safe(bytes[at - 1]) {
                continue;
            }
            let start = at + format.prefix.len();
            let length = bytes[start..].iter().take_while(|b| (format.alphabet)(**b)).count();
            let ends_cleanly = bytes.get(start + length).is_none_or(|b| !url_safe(*b));
            if !format.length.contains(&length) || !ends_cleanly || !looks_issued(&text[start..start + length]) {
                continue;
            }
            let message = format!("a {} token in `{}…` form is committed here", format.provider, format.prefix);
            out.push(cx.text_finding(&HARDCODED_SECRET, at as u32, (start + length) as u32, format.prefix, message));
        }
    }
    const BEGIN: &str = "-----BEGIN ";
    for (at, _) in text.match_indices(BEGIN) {
        let after = &text[at + BEGIN.len()..];
        let Some(close) = after.find("-----") else { continue };
        let label = &after[..close];
        if !label.ends_with("PRIVATE KEY") || label.len() > 40 {
            continue;
        }
        let body: String = after[close + 5..].chars().take_while(|c| *c != '-').filter(char::is_ascii_alphanumeric).collect();
        if body.len() < 64 || !looks_issued(&body) {
            continue;
        }
        let end = (at + BEGIN.len() + close + 5) as u32;
        out.push(cx.text_finding(&HARDCODED_SECRET, at as u32, end, label, format!("a PEM `{label}` is committed here")));
    }
}

// ---- unsafe-iframe-sandbox ----

/// Whether a sandbox value grants both tokens that together undo the sandbox.
fn escapes_sandbox(value: &str) -> bool {
    let tokens: Vec<&str> = value.split_ascii_whitespace().collect();
    tokens.contains(&"allow-scripts") && tokens.contains(&"allow-same-origin")
}

const SANDBOX_MESSAGE: &str = "`allow-scripts` with `allow-same-origin` lets a same-origin framed page script its way out of the sandbox";

/// `<iframe sandbox="allow-scripts allow-same-origin">` showing a same-origin document: `srcDoc`, a
/// relative or `blob:` URL, or no `src`. A cross-origin page cannot reach the parent's DOM to lift it.
fn iframe_element(cx: &Cx, element: &JSXOpeningElement, out: &mut Vec<Finding>) {
    let JSXElementName::Identifier(name) = &element.name else { return };
    if name.name != "iframe" {
        return;
    }
    let mut sandbox = None;
    let mut same_origin = true;
    for item in &element.attributes {
        let JSXAttributeItem::Attribute(attribute) = item else { return };
        let JSXAttributeName::Identifier(key) = &attribute.name else { continue };
        let value = match &attribute.value {
            Some(JSXAttributeValue::StringLiteral(s)) => s.value.as_str(),
            Some(JSXAttributeValue::ExpressionContainer(c)) => match c.expression.as_expression().map(Expression::get_inner_expression) {
                Some(Expression::StringLiteral(s)) => s.value.as_str(),
                Some(Expression::TemplateLiteral(t)) if t.expressions.is_empty() => t.quasis[0].value.cooked.and_then(|c| c.as_str()),
                _ => None,
            },
            _ => None,
        };
        match key.name.as_str() {
            "sandbox" => sandbox = Some((attribute.span, value)),
            "src" => same_origin = value.is_some_and(|url| !["http://", "https://", "//"].iter().any(|p| url.starts_with(p))),
            _ => {}
        }
    }
    if let Some((span, Some(value))) = sandbox
        && same_origin
        && escapes_sandbox(value)
    {
        out.push(cx.text_finding(&UNSAFE_IFRAME_SANDBOX, span.start, span.end, "sandbox", SANDBOX_MESSAGE.to_string()));
    }
}

/// `frame.setAttribute('sandbox', 'allow-scripts allow-same-origin')`.
fn set_sandbox_attribute(cx: &Cx, node: NodeId, call: &CallExpression, out: &mut Vec<Finding>) {
    let Expression::StaticMemberExpression(callee) = call.callee.get_inner_expression() else { return };
    if callee.property.name != "setAttribute" {
        return;
    }
    let mut args = call.arguments.iter().filter_map(|a| a.as_expression().map(Expression::get_inner_expression));
    let (Some(Expression::StringLiteral(name)), Some(Expression::StringLiteral(value))) = (args.next(), args.next()) else { return };
    if name.value.as_str() == Some("sandbox") && value.value.as_str().is_some_and(escapes_sandbox) {
        out.push(cx.finding(&UNSAFE_IFRAME_SANDBOX, node, SANDBOX_MESSAGE.to_string()));
    }
}

/// `frame.sandbox = 'allow-scripts allow-same-origin'`.
fn assign_sandbox(cx: &Cx, node: NodeId, assign: &AssignmentExpression, out: &mut Vec<Finding>) {
    let Some(member) = assign.left.as_member_expression() else { return };
    if member.static_property_name().and_then(|n| n.as_str()) != Some("sandbox") {
        return;
    }
    if let Expression::StringLiteral(value) = assign.right.get_inner_expression()
        && value.value.as_str().is_some_and(escapes_sandbox)
    {
        out.push(cx.finding(&UNSAFE_IFRAME_SANDBOX, node, SANDBOX_MESSAGE.to_string()));
    }
}
