//! Engine 1, text: where a string comes from outside the program (a URL, a path, a header, stored or
//! typed text), the platform objects that hand it out, the separators its grammar lets appear zero
//! times or more than once, and the inputs that break code assuming otherwise.

use super::numeric::NONE;

/// The grammar of external text, as bits.
pub const URL: u8 = 1;
pub const PATH: u8 = 1 << 1;
pub const HEADER: u8 = 1 << 2;
/// Text a person typed or a process was given: arguments, the environment, a search parameter.
pub const TEXT: u8 = 1 << 3;
pub const STORAGE: u8 = 1 << 4;

/// What is known about one string, or one array of strings that `split` made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Text {
    /// The atom of its only possible value, or `NONE`.
    pub exact: u32,
    /// The grammars of the external text it carries.
    pub kinds: u8,
    /// The op that brought the external text in.
    pub source: u32,
    /// An array from `s.split(sep)`: the atom of `sep`, and the split call.
    pub split: u32,
    pub split_at: u32,
    /// A key that cannot name a prototype property: checked against what the object has
    /// (`Object.hasOwn(o, k)`, `set.has(k)`), cast to known keys, or built around a separator.
    pub checked: bool,
}

impl Text {
    pub const NOTHING: Text = Text { exact: NONE, kinds: 0, source: NONE, split: NONE, split_at: NONE, checked: false };

    pub fn exact(atom: u32) -> Text {
        Text { exact: atom, ..Text::NOTHING }
    }

    pub fn external(kinds: u8, at: u32) -> Text {
        Text { kinds, source: at, ..Text::NOTHING }
    }

    pub fn join(self, b: Text) -> Text {
        Text {
            exact: if self.exact == b.exact { self.exact } else { NONE },
            kinds: self.kinds | b.kinds,
            source: self.source.min(b.source),
            split: if self.split == b.split { self.split } else { NONE },
            split_at: if self.split == b.split { self.split_at.min(b.split_at) } else { NONE },
            checked: self.checked && b.checked,
        }
    }

    /// What a string method that keeps the text's grammar returns: `slice`, `trim`, `toLowerCase`.
    pub fn derived(self) -> Text {
        Text { exact: NONE, split: NONE, split_at: NONE, checked: false, ..self }
    }
}

/// A platform object that hands out external text through its fields and methods.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Host {
    #[default]
    None,
    Window,
    Document,
    Location,
    Process,
    Argv,
    Env,
    Url,
    SearchParams,
    /// A `fetch` response or a `Request`: its `url`, `headers`, `text()` and `json()`.
    Response,
    Headers,
    Storage,
}

/// The host an undeclared name is: `location`, `window.location`'s owner, `process`.
pub fn global(name: &str) -> Host {
    match name {
        "window" | "globalThis" | "self" => Host::Window,
        "document" => Host::Document,
        "location" => Host::Location,
        "process" => Host::Process,
        "localStorage" | "sessionStorage" => Host::Storage,
        _ => Host::None,
    }
}

/// What reading `key` of `host` gives: another host, or text of some grammar.
pub fn field(host: Host, key: Option<&str>) -> (Host, u8) {
    match (host, key) {
        (Host::Window, Some("location")) | (Host::Document, Some("location")) => (Host::Location, 0),
        (Host::Window, Some("document")) => (Host::Document, 0),
        (Host::Window, Some("localStorage" | "sessionStorage")) => (Host::Storage, 0),
        (Host::Document, Some("URL" | "referrer" | "documentURI")) => (Host::None, URL),
        (Host::Document, Some("cookie")) => (Host::None, HEADER),
        (Host::Location, Some("href" | "hash" | "search" | "pathname" | "host" | "hostname" | "origin")) => (Host::None, URL),
        (Host::Url, Some("href" | "hash" | "search" | "pathname" | "username" | "password")) => (Host::None, URL),
        (Host::Url, Some("searchParams")) => (Host::SearchParams, 0),
        (Host::Process, Some("argv")) => (Host::Argv, 0),
        (Host::Process, Some("env")) => (Host::Env, 0),
        // `process.argv[2]`, `process.env.HOME`.
        (Host::Argv, None) | (Host::Env, Some(_)) => (Host::None, TEXT),
        (Host::Response, Some("url")) => (Host::None, URL),
        (Host::Response, Some("headers")) => (Host::Headers, 0),
        _ => (Host::None, 0),
    }
}

/// What calling `name` on `host` gives.
pub fn method(host: Host, name: &str) -> (Host, u8) {
    match (host, name) {
        (Host::Headers, "get") => (Host::None, HEADER),
        (Host::SearchParams, "get") => (Host::None, TEXT),
        (Host::Storage, "getItem") => (Host::None, STORAGE),
        (Host::Response, "text") => (Host::None, TEXT),
        (Host::Process, "cwd") => (Host::None, PATH),
        _ => (Host::None, 0),
    }
}

/// The host `new Name(…)` or a call of the global `name` makes.
pub fn made_by(name: &str, new: bool) -> Host {
    match (name, new) {
        ("URL", true) => Host::Url,
        ("URLSearchParams", true) => Host::SearchParams,
        ("Headers", true) => Host::Headers,
        ("Request" | "Response", true) | ("fetch", false) => Host::Response,
        _ => Host::None,
    }
}

/// String methods whose result keeps the grammar of the text they are called on.
pub fn keeps_grammar(method: &str) -> bool {
    matches!(
        method,
        "slice"
            | "substring"
            | "substr"
            | "trim"
            | "trimStart"
            | "trimEnd"
            | "toLowerCase"
            | "toUpperCase"
            | "replace"
            | "replaceAll"
            | "at"
            | "charAt"
            | "padStart"
            | "padEnd"
            | "normalize"
    )
}

/// The text a separator may appear in zero times or more than once, by its grammar.
pub fn sep_varies(kinds: u8, sep: &str) -> bool {
    let url = kinds & URL != 0 && matches!(sep, "#" | "?" | "=" | "&" | "/");
    let path = kinds & PATH != 0 && matches!(sep, "." | "/");
    let header = kinds & HEADER != 0 && matches!(sep, ";" | "=" | ",");
    let free = kinds & (TEXT | STORAGE) != 0 && !sep.is_empty();
    url || path || header || free
}

pub fn grammar_name(kinds: u8) -> &'static str {
    match kinds {
        k if k & URL != 0 => "a URL",
        k if k & PATH != 0 => "a path",
        k if k & HEADER != 0 => "a header",
        k if k & STORAGE != 0 => "stored text",
        _ => "external text",
    }
}

/// How a `split` result is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitRead {
    /// `parts[k]`, `k > 0`: meant as everything after the `k`th separator.
    Index(u32),
    /// `parts.pop()`, `parts.at(-1)`: meant as the part after the last separator, an extension.
    Last,
}

/// An input on which `text.split(sep)` read as `read` gives the wrong part, or `None` when the read
/// is right for every input: the last part after `/` is a path's last segment, as meant.
pub fn split_counterexample(sep: &str, read: SplitRead) -> Option<String> {
    match read {
        SplitRead::Index(k) => Some((0..=k).map(|i| format!("{sep}{}", char::from(b'a' + (i % 26) as u8))).collect()),
        SplitRead::Last if sep == "/" => None,
        // No separator at all: the whole name comes back as if it were the part after one.
        SplitRead::Last if sep == "." => Some("a".to_string()),
        SplitRead::Last => Some(format!("a{sep}b{sep}c")),
    }
}

/// A platform function that throws on some text: `decodeURIComponent('%')` throws a `URIError`.
#[derive(Debug)]
pub struct Partial {
    pub name: &'static str,
    /// Called with `new`.
    pub new: bool,
    /// It throws only when called with this many arguments: `new URL(x)` without a base.
    pub args: Option<usize>,
    pub fault: &'static str,
    pub input: &'static str,
}

pub static PARTIAL: &[Partial] = &[
    Partial { name: "decodeURIComponent", new: false, args: None, fault: "throws a `URIError`", input: "%" },
    Partial { name: "decodeURI", new: false, args: None, fault: "throws a `URIError`", input: "%" },
    Partial { name: "atob", new: false, args: None, fault: "throws an `InvalidCharacterError`", input: "%" },
    Partial { name: "BigInt", new: false, args: None, fault: "throws a `SyntaxError`", input: "%" },
    Partial { name: "URL", new: true, args: Some(1), fault: "throws a `TypeError`", input: "%" },
];

pub fn partial(name: &str, new: bool, args: usize) -> Option<&'static Partial> {
    PARTIAL.iter().find(|p| p.name == name && p.new == new && p.args.is_none_or(|n| n == args))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_counterexample_has_the_separator_more_than_once() {
        assert_eq!(split_counterexample("#", SplitRead::Index(1)).as_deref(), Some("#a#b"));
        assert_eq!(split_counterexample(".", SplitRead::Last).as_deref(), Some("a"));
        assert_eq!(split_counterexample("/", SplitRead::Last), None);
    }

    #[test]
    fn each_grammar_has_its_separators() {
        assert!(sep_varies(URL, "#"));
        assert!(!sep_varies(URL, "."));
        assert!(sep_varies(PATH, "."));
        assert!(sep_varies(HEADER, ";"));
        assert!(!sep_varies(0, "#"));
    }
}
