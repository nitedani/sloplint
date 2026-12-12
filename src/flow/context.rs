//! Where each hole of a built string lands once the text is parsed as HTML or as a URL: the
//! tokenizer runs over the literal pieces only, so a hole is classified by the text around it,
//! never by what the hole holds.

/// One piece of a built string: literal text, or a hole the program fills.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part<'a> {
    Text(&'a str),
    Hole,
}

/// Where a hole sits in HTML.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Html {
    /// Text between tags: `<p>${x}</p>`.
    Data,
    /// Inside a tag but outside an attribute value: `<p ${x}>`, `<${x}>`.
    Tag,
    /// A quoted attribute value; `url` for an attribute that holds a URL (`href`, `src`, …).
    Quoted {
        quote: u8,
        url: bool,
    },
    Unquoted {
        url: bool,
    },
    /// Inside `<script>…</script>`: `</script>` or `<!--` in the hole ends or alters the script.
    Script,
    /// `<style>`, `<textarea>`, `<title>`, a comment: text only its end tag or `-->` ends.
    Raw,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Data,
    TagOpen,
    TagName,
    EndTagName,
    BeforeAttribute,
    AttributeName,
    AfterAttributeName,
    BeforeValue,
    Value(u8),
    Unquoted,
    Script,
    Raw,
    Comment,
}

/// The HTML context of each hole, in order, or `None` when the literal text never opens a tag: a
/// string with no `<` followed by a letter, `/` or `!` is not markup.
pub fn html(parts: &[Part]) -> Option<Vec<Html>> {
    let markup = parts.iter().any(|p| match p {
        Part::Text(t) => t.as_bytes().windows(2).any(|w| w[0] == b'<' && (w[1].is_ascii_alphabetic() || matches!(w[1], b'/' | b'!'))),
        Part::Hole => false,
    });
    markup.then(|| tokenize(parts, State::Data))
}

/// The context of each hole of a fragment that is one attribute of a tag, built apart and placed
/// inside a tag by its caller: `${name}=${value}`. Only that shape qualifies, a computed name, then
/// `=`, `="` or `='`, then the value: `--flag=${value}` and `key=${value}` are command lines and
/// config text as often as markup.
pub fn attributes(parts: &[Part]) -> Option<Vec<Html>> {
    let shaped = matches!(parts, [Part::Hole, Part::Text("=" | "=\"" | "='"), Part::Hole, ..])
        && parts.iter().all(|p| !matches!(p, Part::Text(t) if t.contains(['<', '>'])));
    shaped.then(|| tokenize(parts, State::BeforeAttribute))
}

const URL_ATTRIBUTES: &[&str] = &["href", "src", "action", "formaction", "xlink:href", "poster", "srcset", "data", "ping"];
/// Elements whose text only their own end tag ends.
const RAW_ELEMENTS: &[&str] = &["style", "textarea", "title", "xmp", "iframe", "noembed", "noframes", "noscript"];

fn tokenize(parts: &[Part], start: State) -> Vec<Html> {
    let mut state = start;
    let mut tag = String::new();
    let mut attribute = String::new();
    let mut holes = Vec::new();
    for part in parts {
        let text = match part {
            Part::Hole => {
                let url = URL_ATTRIBUTES.contains(&attribute.as_str());
                holes.push(match state {
                    State::Data => Html::Data,
                    State::Value(quote) => Html::Quoted { quote, url },
                    State::Unquoted | State::BeforeValue => Html::Unquoted { url },
                    State::Script => Html::Script,
                    State::Raw | State::Comment => Html::Raw,
                    _ => Html::Tag,
                });
                // A hole where a name goes is (part of) the attribute's name.
                match state {
                    State::BeforeValue => state = State::Unquoted,
                    State::BeforeAttribute | State::AttributeName | State::AfterAttributeName => {
                        attribute.clear();
                        state = State::AttributeName;
                    }
                    _ => {}
                }
                continue;
            }
            Part::Text(text) => text.as_bytes(),
        };
        let mut i = 0;
        while i < text.len() {
            let c = text[i];
            state = match state {
                State::Data if text[i..].starts_with(b"<!--") => {
                    i += 3;
                    State::Comment
                }
                State::Data if c == b'<' => State::TagOpen,
                State::Data => State::Data,
                State::TagOpen => match c {
                    b'/' => State::EndTagName,
                    c if c.is_ascii_alphabetic() => {
                        tag = String::from(c.to_ascii_lowercase() as char);
                        State::TagName
                    }
                    _ => State::Data,
                },
                State::TagName => match c {
                    b'>' => open(&tag),
                    c if c.is_ascii_whitespace() || c == b'/' => State::BeforeAttribute,
                    c => {
                        tag.push(c.to_ascii_lowercase() as char);
                        State::TagName
                    }
                },
                State::EndTagName if c == b'>' => State::Data,
                State::EndTagName => State::EndTagName,
                State::BeforeAttribute | State::AfterAttributeName => match c {
                    b'>' => open(&tag),
                    b'=' if state == State::AfterAttributeName => State::BeforeValue,
                    c if c.is_ascii_whitespace() || c == b'/' => state,
                    c => {
                        attribute = String::from(c.to_ascii_lowercase() as char);
                        State::AttributeName
                    }
                },
                State::AttributeName => match c {
                    b'=' => State::BeforeValue,
                    b'>' => open(&tag),
                    c if c.is_ascii_whitespace() => State::AfterAttributeName,
                    c => {
                        attribute.push(c.to_ascii_lowercase() as char);
                        State::AttributeName
                    }
                },
                State::BeforeValue => match c {
                    b'"' | b'\'' => State::Value(c),
                    b'>' => open(&tag),
                    c if c.is_ascii_whitespace() => State::BeforeValue,
                    _ => State::Unquoted,
                },
                State::Value(quote) if c == quote => {
                    attribute.clear();
                    State::BeforeAttribute
                }
                State::Value(quote) => State::Value(quote),
                State::Unquoted => match c {
                    b'>' => open(&tag),
                    c if c.is_ascii_whitespace() => {
                        attribute.clear();
                        State::BeforeAttribute
                    }
                    _ => State::Unquoted,
                },
                State::Script | State::Raw if closes(&text[i..], &tag) => {
                    i += 1 + tag.len();
                    State::EndTagName
                }
                State::Script | State::Raw => state,
                State::Comment if text[i..].starts_with(b"-->") => {
                    i += 2;
                    State::Data
                }
                State::Comment => State::Comment,
            };
            i += 1;
        }
    }
    holes
}

/// Whether `rest` starts with the end tag of `tag`: `</script`.
fn closes(rest: &[u8], tag: &str) -> bool {
    rest.len() >= tag.len() + 2 && rest.starts_with(b"</") && rest[2..2 + tag.len()].eq_ignore_ascii_case(tag.as_bytes())
}

/// The state after the `>` of an opening tag.
fn open(tag: &str) -> State {
    if tag == "script" {
        State::Script
    } else if RAW_ELEMENTS.contains(&tag) {
        State::Raw
    } else {
        State::Data
    }
}

/// Where a hole sits in a URL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Url {
    /// Nothing before it: the hole decides the scheme and host.
    Whole,
    /// Right after `scheme://`, or a protocol-relative `//`: the hole is the host.
    Host,
    /// After a literal host, before any `/`, `?`, `#` or `:`: `'http://localhost' + x` lets `x`
    /// continue the host (`.evil.example`) or end it (`@evil.example`).
    AfterHost,
    Port,
    Path,
    Query,
    Fragment,
}

/// The URL position of each hole, in order.
pub fn url(parts: &[Part]) -> Vec<Url> {
    let mut position = Url::Whole;
    let mut seen = String::new();
    let mut holes = Vec::new();
    for part in parts {
        match part {
            // A hole that starts the URL stands for its scheme and host; what follows it is a path.
            Part::Hole => {
                holes.push(position);
                if position == Url::Whole {
                    position = Url::Path;
                }
            }
            Part::Text(text) => {
                for c in text.chars() {
                    seen.push(c);
                    position = match (position, c) {
                        (Url::Whole, _) => start(&seen).unwrap_or(Url::Whole),
                        (Url::Fragment, _) | (_, '#') => Url::Fragment,
                        (_, '?') => Url::Query,
                        (Url::Query, _) => Url::Query,
                        (Url::Host | Url::AfterHost | Url::Port, '/') => Url::Path,
                        (Url::Host | Url::AfterHost, ':') => Url::Port,
                        (Url::Host | Url::AfterHost, _) => Url::AfterHost,
                        (other, _) => other,
                    };
                }
            }
        }
    }
    holes
}

/// The position after the literal start of a URL, once it says which part follows: `scheme://`
/// and `//` open the host; a `/`, `.`, `?` or `#` start, or text that is no scheme, is relative.
fn start(seen: &str) -> Option<Url> {
    match seen {
        "/" => return None,
        "//" => return Some(Url::Host),
        _ if seen.starts_with(['/', '.', '?', '#']) => return Some(Url::Path),
        _ => {}
    }
    let scheme_char = |c: char| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.');
    let Some((scheme, rest)) = seen.split_once(':') else {
        // Still possibly a scheme: wait for its `:`.
        return if seen.chars().all(scheme_char) { None } else { Some(Url::Path) };
    };
    let scheme_ok = scheme.starts_with(|c: char| c.is_ascii_alphabetic()) && scheme.chars().all(scheme_char);
    match rest {
        _ if !scheme_ok => Some(Url::Path),
        "" | "/" => None,
        "//" => Some(Url::Host),
        // `mailto:`, `data:`: no authority.
        _ => Some(Url::Path),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Part::{Hole, Text};

    #[test]
    fn script_data_is_classified_by_the_tag_before_it() {
        let parts = [Text("<script"), Hole, Text(">document.title = "), Hole, Text("</script><p>"), Hole];
        assert_eq!(html(&parts), Some(vec![Html::Tag, Html::Script, Html::Data]));
    }

    #[test]
    fn attribute_values_keep_their_quote_and_url_kind() {
        let parts = [Text("<a href=\""), Hole, Text("\" title='"), Hole, Text("' data-x="), Hole, Text(">")];
        assert_eq!(
            html(&parts),
            Some(vec![Html::Quoted { quote: b'"', url: true }, Html::Quoted { quote: b'\'', url: false }, Html::Unquoted { url: false }])
        );
    }

    #[test]
    fn text_without_a_tag_is_not_markup() {
        assert_eq!(html(&[Text("a < b and "), Hole]), None);
        assert_eq!(html(&[Text("Array< "), Hole, Text(">")]), None);
    }

    #[test]
    fn an_attribute_fragment_starts_inside_a_tag() {
        assert_eq!(attributes(&[Hole, Text("="), Hole]), Some(vec![Html::Tag, Html::Unquoted { url: false }]));
        assert_eq!(attributes(&[Text("a "), Hole]), None);
        assert_eq!(attributes(&[Text("--projects="), Hole]), None);
    }

    #[test]
    fn only_holes_in_the_host_are_in_the_authority() {
        assert_eq!(url(&[Text("http://localhost"), Hole]), vec![Url::AfterHost]);
        assert_eq!(url(&[Text("https://"), Hole, Text("/api?q="), Hole, Text("#"), Hole]), vec![Url::Host, Url::Query, Url::Fragment]);
        assert_eq!(url(&[Hole, Text("/films/"), Hole]), vec![Url::Whole, Url::Path]);
        assert_eq!(url(&[Text("/api/"), Hole]), vec![Url::Path]);
        assert_eq!(url(&[Text("http://localhost:"), Hole]), vec![Url::Port]);
        assert_eq!(url(&[Text("https://x.io/films/"), Hole, Text(".json")]), vec![Url::Path]);
    }
}
