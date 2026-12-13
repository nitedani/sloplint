use super::Cx;
use crate::finding::Finding;
use crate::markdown::{self, Markdown};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, ast::Expression};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "ai-prose-comment",
    summary: "Comment or Markdown prose that repeats an operation, announces a transition or makes an unsupported claim",
    help: "say it plainly, or delete it",
    profile: None,
    priority: Priority::P4,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::LocalAndMarkdown(check, check_markdown),
    rewitness: None,
};

/// Idioms people rarely write and generated prose leans on: one is enough.
const IDIOMS: &[&str] = &[
    "it is worth noting",
    "it's worth noting",
    "it is important to note",
    "it's important to note",
    "let's dive in",
    "here's the thing",
    "serves as a testament",
    "stands as a testament",
    "left an indelible mark",
    "watershed moment",
    "tapestry of",
    "symphony of",
    "beacon of",
    "in the realm of",
    "in the landscape of",
    "pave the way for",
    "paves the way for",
    "shed light on",
    "sheds light on",
    "delve into",
    "delves into",
    "delving into",
];
/// Words people use alone too, each with its forms: two different ones in one comment or paragraph
/// read as generated, or one beside an em-dash.
const BUZZWORDS: &[&[&str]] = &[
    &["leverage", "leverages", "leveraging", "leveraged"],
    &["utilize", "utilizes", "utilizing", "utilized", "utilise", "utilises", "utilising"],
    &["bolster", "bolsters", "bolstering"],
    &["unveil", "unveils", "unveiling"],
    &["streamline", "streamlines", "streamlined", "streamlining"],
    &["foster", "fosters", "fostering"],
    &["elucidate", "elucidates"],
    &["ascertain", "ascertains"],
    &["endeavor", "endeavors", "endeavour", "endeavours"],
    &["robust", "robustly", "robustness"],
    &["seamless", "seamlessly"],
    &["comprehensive", "comprehensively"],
    &["pivotal"],
    &["transformative"],
    &["cutting-edge"],
    &["groundbreaking"],
    &["multifaceted"],
    &["holistic"],
    &["paramount"],
    &["myriad"],
    &["plethora"],
    &["furthermore"],
    &["moreover"],
    &["notwithstanding"],
    &["underscores the"],
    &["delve", "delves", "delving"],
    &["in today's"],
    &["that being said"],
    &["at its core"],
    &["play a significant role", "plays a significant role"],
];
/// `it's not X, it's Y`: the contrast generated prose sets up to sound decisive.
const CONTRAST_OPENERS: &[&str] = &["it's not ", "it is not ", "it isn't ", "this isn't ", "this is not ", "that's not ", "that isn't "];
const CONTRAST_QUALIFIERS: &[&str] = &["just ", "only ", "about ", "merely ", "simply "];
const CONTRAST_CLOSERS: &[&str] = &["it's ", "it is ", "this is ", "that's ", "that is "];
/// How long the `X` of `it's not X, it's Y` may be, in bytes.
const MAX_CONTRAST: usize = 60;
/// How a commented-out line of code starts: a declaration, a statement or JSX.
const CODE_OPENERS: &[&str] =
    &["import ", "export ", "const ", "function ", "class ", "interface ", "if (", "for (", "while (", "switch (", "} else"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut repeated: BTreeMap<Vec<String>, Vec<_>> = BTreeMap::new();
    let mut attached = BTreeSet::new();
    for (comment, body) in cx.comments() {
        if comment.is_legal() || is_code(body) {
            continue;
        }
        let text = markdown::author_text(body).to_ascii_lowercase();
        let start = comment.content_span().start;
        if let Some((range, reason)) = diagnose(&text) {
            let phrase = &body[range.clone()];
            out.push(cx.text_finding(
                &RULE,
                start + range.start as u32,
                start + range.end as u32,
                phrase,
                format!("remove `{phrase}`: {reason}"),
            ));
            continue;
        }
        if !cx.stands_alone(comment) || protected(&text) {
            continue;
        }
        let Some((at, clause)) = markdown::clauses(&text).next() else { continue };
        if !english(clause) || constraint(clause) {
            continue;
        }
        let tokens = normalized(&body[at..at + clause.len()]);
        if tokens.len() < 2 {
            continue;
        }
        attached.insert(comment.attached_to);
        repeated.entry(tokens).or_default().push((start + at as u32, &body[at..at + clause.len()], comment.attached_to));
    }
    if repeated.is_empty() {
        return;
    }
    let mut actions = BTreeMap::new();
    for node in cx.nodes() {
        let kind = node.kind();
        let start = kind.span().start;
        if attached.contains(&start)
            && !actions.contains_key(&start)
            && let Some(words) = action(kind, cx.text())
        {
            actions.insert(start, words);
        }
    }
    for (tokens, sites) in repeated {
        let distinct = sites.iter().map(|(_, _, start)| start).collect::<BTreeSet<_>>();
        let boilerplate = distinct.len() >= 3
            && tokens.len() >= 3
            && tokens.iter().any(|w| {
                matches!(
                    w.as_str(),
                    "handle"
                        | "process"
                        | "perform"
                        | "helper"
                        | "function"
                        | "method"
                        | "operation"
                        | "logic"
                        | "task"
                        | "implementation"
                        | "necessary"
                        | "required"
                )
            });
        for (start, phrase, node) in sites {
            let reason = if actions.get(&node).is_some_and(|(verb, operands)| {
                let (action, objects) = tokens.split_first().expect("two or more words");
                (verb.is_empty() && operands.first() == Some(action) || verb == action)
                    && objects.iter().all(|word| operands.contains(word))
            }) {
                "it repeats the adjacent operation"
            } else if boilerplate {
                "the same introduction appears on unrelated operations"
            } else {
                continue;
            };
            out.push(cx.text_finding(&RULE, start, start + phrase.len() as u32, phrase, format!("remove `{phrase}`: {reason}")));
        }
    }
}

fn action(kind: AstKind<'_>, source: &str) -> Option<(&'static str, Vec<String>)> {
    let (verb, span) = match kind {
        AstKind::ExpressionStatement(s) => match s.expression.get_inner_expression() {
            Expression::UpdateExpression(e) => (if e.operator.as_str() == "++" { "increment" } else { "decrement" }, e.argument.span()),
            Expression::AssignmentExpression(e) => (
                match e.operator.as_str() {
                    "+=" => "increment",
                    "-=" => "decrement",
                    "=" => "set",
                    _ => return None,
                },
                e.span,
            ),
            Expression::CallExpression(c) => {
                if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() {
                    let mut words = normalized(m.property.name.as_str());
                    words.extend(normalized(c.span.source_text(source)));
                    return Some(("", words));
                }
                ("", c.span)
            }
            Expression::UnaryExpression(e) if e.operator.as_str() == "delete" => ("delete", e.argument.span()),
            _ => return None,
        },
        AstKind::IfStatement(s) => ("check", s.test.span()),
        AstKind::ReturnStatement(s) => ("return", s.argument.as_ref()?.span()),
        AstKind::ThrowStatement(s) => ("throw", s.argument.span()),
        AstKind::VariableDeclaration(v) if v.declarations.len() == 1 => {
            let d = &v.declarations[0];
            let mut words = normalized(d.init.as_ref()?.span().source_text(source));
            words.extend(normalized(d.id.span().source_text(source)));
            return Some(("", words));
        }
        AstKind::Function(f) => ("", f.id.as_ref()?.span),
        _ => return None,
    };
    Some((verb, normalized(span.source_text(source))))
}

fn normalized(text: &str) -> Vec<String> {
    super::words(text)
        .into_iter()
        .filter_map(|word| {
            let stem = word.strip_suffix('s').filter(|w| !w.ends_with('s')).unwrap_or(&word);
            match word.as_str() {
                "a" | "an" | "the" | "to" | "of" | "if" | "is" | "has" | "this" | "we" | "now" => None,
                "increase" | "advance" | "increments" | "increases" | "incrementing" => Some("increment".into()),
                "decrease" | "decrements" | "decreases" | "decrementing" => Some("decrement".into()),
                _ => Some(stem.to_string()),
            }
        })
        .collect()
}

fn protected(text: &str) -> bool {
    let head = text.trim_start_matches(|c: char| c.is_whitespace() || c == '*');
    [
        "@ts-",
        "@license",
        "@preserve",
        "copyright",
        "spdx-license-",
        "eslint-",
        "prettier-",
        "slopzero-ignore",
        "generated by",
        "@generated",
        "example:",
        "for example,",
        "worked example:",
        "diagnostic:",
        "@example",
    ]
    .iter()
    .any(|prefix| head.starts_with(prefix))
}

fn english(text: &str) -> bool {
    !text.chars().any(|c| c.is_alphabetic() && !c.is_ascii())
        && !text.split_whitespace().any(|w| {
            matches!(w, "und" | "oder" | "der" | "die" | "das" | "pour" | "avec" | "une" | "les" | "des" | "para" | "los" | "las" | "una")
        })
}

fn constraint(text: &str) -> bool {
    text.contains(['#', '%'])
        || text.chars().any(|c| c.is_ascii_digit())
        || text.split(|c: char| !c.is_alphabetic()).any(|w| {
            matches!(
                w,
                "abi"
                    | "unsafe"
                    | "before"
                    | "after"
                    | "until"
                    | "unless"
                    | "because"
                    | "must"
                    | "never"
                    | "only"
                    | "order"
                    | "otherwise"
                    | "race"
                    | "hazard"
                    | "invariant"
                    | "limit"
                    | "avoid"
                    | "prevents"
            )
        })
}

fn diagnose(text: &str) -> Option<(std::ops::Range<usize>, String)> {
    if protected(text) {
        return None;
    }
    if let Some((range, witness)) = generated(text) {
        let phrase = &text[range.clone()];
        if !phrase.is_empty()
            && (IDIOMS.iter().any(|p| find(phrase, p).is_some()) || witness.contains("it's not X") || english(text) && !constraint(text))
        {
            return Some((range, format!("{witness} adds no explanation")));
        }
    }
    for (start, phrase) in markdown::clauses(text) {
        if !english(phrase) || constraint(phrase) {
            continue;
        }
        let transition = matches!(
            phrase,
            "let's get started" | "let's move on" | "moving on" | "let's begin" | "next up" | "that concludes this section"
        ) || phrase.ends_with("the next step")
            && ["moving on", "now for", "let's move to"].iter().any(|p| phrase.starts_with(p));
        let promotional = phrase.starts_with("this ")
            && ["better", "easier", "cleaner", "simpler", "experience", "readability"].iter().any(|w| phrase.ends_with(w))
            && phrase.split_whitespace().count() <= 6
            || phrase.ends_with(" solution") && phrase.contains(" and ") && phrase.split_whitespace().count() <= 6
            || phrase == "for a better user experience";
        if transition || promotional {
            return Some((
                start..start + phrase.len(),
                if transition { "it only announces a transition" } else { "it claims a benefit without saying what changes" }.to_owned(),
            ));
        }
    }
    None
}

fn check_markdown(doc: &Markdown, out: &mut Vec<Finding>) {
    for paragraph in doc.paragraphs() {
        let Some((range, reason)) = diagnose(&paragraph.text.to_ascii_lowercase()) else { continue };
        let (line, from) = paragraph.locate(range.start);
        let to = from + range.len().min(doc.lines[line].text.len() - from);
        let phrase = &doc.lines[line].text[from..to];
        out.push(doc.finding(&RULE, line, from, to, phrase, format!("remove `{phrase}`: {reason}")));
    }
}

/// Technical noun phrases use these as terms of art, independently of the surrounding prose.
fn technical(text: &str, at: usize, word: &str) -> bool {
    let noun = text[at + word.len()..].split_whitespace().next().unwrap_or("").trim_end_matches(|c: char| !c.is_alphabetic());
    match word {
        "leverage" => matches!(noun, "score" | "scores" | "ratio" | "ratios" | "point" | "points" | "coefficient"),
        "robust" => matches!(noun, "regression" | "estimator" | "estimators" | "covariance" | "variance" | "loss" | "statistics"),
        _ => false,
    }
}

/// What makes lower-case `text` read as generated: the first idiom or contrast, else two different
/// buzzwords or one beside an em-dash. Its bytes and the witness, in backticks.
fn generated(text: &str) -> Option<(std::ops::Range<usize>, String)> {
    let idiom = IDIOMS.iter().filter_map(|p| {
        find(text, p).map(|at| {
            let bytes = if text[at..].starts_with(p) { p.len() } else { p.replace('\'', "’").len() };
            (at..at + bytes, p.to_string())
        })
    });
    if let Some((range, idiom)) = idiom.chain(contrast(text)).min_by_key(|(range, _)| range.start) {
        return Some((range, format!("`{idiom}`")));
    }
    let mut words: Vec<(usize, &str)> = BUZZWORDS
        .iter()
        .filter_map(|forms| forms.iter().filter_map(|f| find(text, f).filter(|&at| !technical(text, at, f)).map(|at| (at, *f))).min())
        .collect();
    words.sort_unstable();
    let &(at, first) = words.first()?;
    let witness = words.iter().map(|(_, w)| format!("`{w}`")).collect::<Vec<_>>().join(", ");
    match words.len() {
        1 if text.contains('\u{2014}') => Some((at..at + first.len(), format!("{witness} beside an em-dash"))),
        1 => None,
        _ => Some((at..at + first.len(), witness)),
    }
}

/// `it's not X, it's Y`, `this isn't just X. It's Y`, with any apostrophe.
fn contrast(text: &str) -> Option<(std::ops::Range<usize>, String)> {
    for opener in CONTRAST_OPENERS {
        let Some(at) = find(text, opener) else { continue };
        let mut rest = text[at..].strip_prefix(opener).or_else(|| text[at..].strip_prefix(&opener.replace('\'', "’")))?;
        rest = CONTRAST_QUALIFIERS.iter().find_map(|q| rest.strip_prefix(q)).unwrap_or(rest);
        let Some((cut, separator)) = rest.char_indices().find(|(_, c)| matches!(c, ',' | '.' | ';' | ':' | '\u{2014}')) else { continue };
        if cut == 0 || cut > MAX_CONTRAST {
            continue;
        }
        let after = &rest[cut + separator.len_utf8()..];
        let closer = after.trim_start();
        if CONTRAST_CLOSERS.iter().any(|c| closer.starts_with(c) || closer.starts_with(&c.replace('\'', "\u{2019}"))) {
            let end = text.len() - closer.len();
            return Some((at..end, "it's not X, it's Y".to_string()));
        }
    }
    None
}

/// Where `phrase` first occurs in `text` as whole words, with `'` or `’` for its apostrophes.
fn find(text: &str, phrase: &str) -> Option<usize> {
    let curly = phrase.replace('\'', "\u{2019}");
    [phrase, curly.as_str()].iter().filter_map(|p| whole_word(text, p)).min()
}

fn whole_word(text: &str, phrase: &str) -> Option<usize> {
    let ends_in_space = phrase.ends_with(' ');
    text.match_indices(phrase).map(|(i, _)| i).find(|&i| {
        let before = text[..i].chars().next_back().is_none_or(|c| !c.is_alphanumeric());
        let after = text[i + phrase.len()..].chars().next().is_none_or(|c| !c.is_alphanumeric());
        before && (after || ends_in_space)
    })
}

/// Whether a comment holds code put out of action rather than prose: half its lines read as code.
fn is_code(body: &str) -> bool {
    let lines: Vec<&str> = body.lines().map(|l| l.trim().trim_start_matches('*').trim()).filter(|l| !l.is_empty()).collect();
    !lines.is_empty() && lines.iter().filter(|l| is_code_line(l)).count() * 2 >= lines.len()
}

fn is_code_line(line: &str) -> bool {
    let tag = line.strip_prefix('<').is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_alphabetic() || c == '/' || c == '>'));
    let call = line.split_once('(').is_some_and(|(callee, args)| {
        !callee.is_empty() && callee.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '$' | '.')) && args.contains(')')
    });
    tag || call
        || line.starts_with(['{', '}', ')', ']'])
        || line.ends_with([';', '{', '}', '(', '['])
        || ["=>", " = ", "===", "!==", "=\"", "={"].iter().any(|s| line.contains(s))
        || CODE_OPENERS.iter().any(|o| line.starts_with(o))
}

#[cfg(test)]
mod tests {
    use super::{generated, is_code};

    fn witness(text: &str) -> Option<String> {
        generated(&text.to_ascii_lowercase()).map(|(_, w)| w)
    }

    #[test]
    fn finds_idioms_and_contrasts() {
        assert_eq!(witness("We delve into it.").as_deref(), Some("`delve into`"));
        assert_eq!(witness("It\u{2019}s worth noting the cache.").as_deref(), Some("`it's worth noting`"));
        assert_eq!(witness("It's not a linter, it's a gate.").as_deref(), Some("`it's not X, it's Y`"));
        assert_eq!(witness("This isn't just a cache. It's the source of truth.").as_deref(), Some("`it's not X, it's Y`"));
        assert_eq!(witness("It is not about speed; it is about trust.").as_deref(), Some("`it's not X, it's Y`"));
        assert_eq!(witness("It's not ready yet because the queue is full."), None);
        assert_eq!(witness("Delveable is a word nobody uses."), None);
    }

    #[test]
    fn needs_two_buzzwords_or_one_beside_an_em_dash() {
        assert_eq!(witness("A robust retry loop."), None);
        assert_eq!(witness("Seamless fallback to the cache."), None);
        assert_eq!(witness("Ensure the lock is held. Note that it is reentrant."), None);
        assert_eq!(witness("Robustly retries, robust by design."), None);
        let cluster = witness("This robust helper seamlessly streamlines comprehensive state handling.");
        assert_eq!(cluster.as_deref(), Some("`robust`, `seamlessly`, `streamlines`, `comprehensive`"));
        assert_eq!(witness("A robust cache \u{2014} fast too.").as_deref(), Some("`robust` beside an em-dash"));
    }

    #[test]
    fn tells_commented_out_code_from_prose() {
        assert!(is_code(" <SectionTitle>Powerful extensions</SectionTitle>\n<div>\n  Seamless and robust integrations.\n</div> "));
        assert!(is_code(" const robust = leverage(cache);"));
        assert!(is_code(" seamless.leverage(robust)"));
        assert!(!is_code(" This robust helper seamlessly streamlines state."));
        assert!(!is_code("*\n * The robust cache, seamless for callers.\n * @param key the key\n "));
    }
}
