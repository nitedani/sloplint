//! Pack E, text: characters and literals of a file. W28 writes the arms.

use super::Cx;
use crate::finding::Finding;
use crate::rules::pack_rule;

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
pub fn walk(_cx: &Cx, _out: &mut Vec<Finding>) {}
