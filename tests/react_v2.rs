mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::tempdir;

fn findings(path: &std::path::Path, rules: &str) -> Vec<Value> {
    let (code, report) = json(path, &["--only", rules, "--fail-on", "none"]);
    assert_eq!(code, 0);
    report["findings"].as_array().unwrap().clone()
}

#[test]
fn state_explosion_groups_nullable_state_reset_by_one_handler() {
    let dir = tempdir().unwrap();
    let source = r"
        import React, { useState as state } from 'react'
        export const Editor = () => {
            const [title, setTitle] = state<string | null>('draft')
            const [author, setAuthor] = React.useState<string | undefined>()
            const [reviewer, setReviewer] = state(null)
            const [language] = state('en')
            const [region] = state('us')
            const [theme] = state('light')
            const [size] = state('medium')
            const [font] = state('serif')
            const [mode] = state('preview')
            const onReset = () => {
                setTitle(null)
                setAuthor(undefined)
                setReviewer(null)
            }
            return <button onClick={onReset}>{title}</button>
        }
    ";
    write(dir.path(), "Editor.tsx", source);
    write(dir.path(), "Editor.test.tsx", source);
    write(dir.path(), "Editor.stories.tsx", source);
    let list = findings(dir.path(), "state-explosion");
    assert_eq!(list.len(), 1);
    let finding = &list[0];
    assert_eq!(finding["path"], "Editor.tsx");
    assert_eq!(finding["measure"], 9);
    let witness = finding["witness"].as_array().unwrap();
    assert_eq!(witness.len(), 10);
    assert_eq!(witness[9]["span"]["line"], 13);

    write(dir.path(), ".slopzero.toml", "[rules]\nstate-explosion = { max = 10 }\n");
    assert!(findings(dir.path(), "state-explosion").is_empty());
}

#[test]
fn an_effect_chain_witness_follows_state_edges() {
    let dir = tempdir().unwrap();
    write(
        dir.path(),
        "Form.tsx",
        r"
        import { useEffect, useState } from 'react'
        export function Form() {
            const [input] = useState('')
            const [trimmed, setTrimmed] = useState('')
            const [folded, setFolded] = useState('')
            const [length, setLength] = useState(0)
            useEffect(() => setTrimmed(input.trim()), [input])
            useEffect(() => setFolded(trimmed.toLowerCase()), [trimmed])
            useEffect(() => setLength(folded.length), [folded])
            return <p>{length}</p>
        }
    ",
    );
    let list = findings(dir.path(), "effect-cascade");
    assert_eq!(list.len(), 1);
    assert_eq!(list[0]["measure"], 3);
    let lines: Vec<_> = list[0]["witness"].as_array().unwrap().iter().map(|w| w["span"]["line"].as_u64().unwrap()).collect();
    assert_eq!(lines, [8, 9, 10]);
}

#[test]
fn independently_written_state_has_three_distinct_effects() {
    let dir = tempdir().unwrap();
    write(
        dir.path(),
        "Panel.tsx",
        r"
        import { useEffect, useState } from 'react'
        export function Panel({ open, queued, ready }) {
            const [label, setLabel] = useState('')
            useEffect(() => setLabel('Opening'), [open])
            useEffect(() => setLabel('Queued'), [queued])
            useEffect(() => setLabel('Ready'), [ready])
            return <p>{label}</p>
        }
    ",
    );
    let list = findings(dir.path(), "effect-cascade");
    assert_eq!(list.len(), 1);
    assert_eq!(list[0]["measure"], 3);
    assert_eq!(list[0]["witness"].as_array().unwrap().len(), 3);
}

#[test]
fn effect_cleanup_keeps_only_the_resources_it_releases() {
    let dir = tempdir().unwrap();
    write(
        dir.path(),
        "Panel.tsx",
        r"
        import { useEffect, useRef } from 'react'
        export function Panel({ tick, refresh }) {
            const interval = useRef(0)
            useEffect(() => {
                const polling = setInterval(tick, 1000)
                interval.current = setInterval(refresh, 2000)
                const worker = new Worker('/worker.js')
                window.addEventListener('scroll', () => refresh())
                return () => {
                    clearInterval(polling)
                    console.log(worker)
                }
            }, [tick, refresh])
            return <p>Panel</p>
        }
    ",
    );
    let list = findings(dir.path(), "uncleaned-resource,uncleared-interval,leaked-listener");
    let mut acquisitions: Vec<_> = list
        .iter()
        .map(|finding| {
            assert_eq!(finding["rule"], "uncleaned-resource");
            finding["witness"][0]["span"]["line"].as_u64().unwrap()
        })
        .collect();
    acquisitions.sort_unstable();
    assert_eq!(acquisitions, [8, 9]);
}
