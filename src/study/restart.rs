//! Crash-prefix and restart-recovery persistence simulation (`--study restart`).

#[path = "file_image.rs"]
pub mod file_image;

use crate::front::study_restart::{self, PersistencePair, RecoveryMode, WriteStrategy};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use file_image::{ModeSimulation, RestartCut, simulate_atomic_temp_rename, simulate_broken_rename, simulate_direct_write};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Serialize)]
struct RestartModeSpec {
    id: String,
    label: String,
    default: bool,
    cuts: Vec<RestartCut>,
}

#[derive(Debug, Clone, Serialize)]
struct RestartInteractive {
    kind: &'static str,
    total_bytes: usize,
    modes: Vec<RestartModeSpec>,
}

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_pairs = study_restart::extract_program(head);
    let base_pairs = base.map(study_restart::extract_program).unwrap_or_default();

    let mut base_by_key: BTreeMap<&str, &PersistencePair> = BTreeMap::new();
    let mut base_by_store: BTreeMap<(&str, &str), &PersistencePair> = BTreeMap::new();
    let mut base_by_reader: BTreeMap<(&str, &str), &PersistencePair> = BTreeMap::new();
    for bp in &base_pairs {
        base_by_key.insert(bp.key.as_str(), bp);
        base_by_store.insert((bp.file_path.as_str(), bp.store_name.as_str()), bp);
        base_by_reader.insert((bp.file_path.as_str(), bp.reader.function_name.as_str()), bp);
    }

    let mut used_ids: BTreeSet<String> = BTreeSet::new();
    let mut cases = Vec::new();
    for pair in &head_pairs {
        let base_pair = base_by_key
            .get(pair.key.as_str())
            .or_else(|| base_by_store.get(&(pair.file_path.as_str(), pair.store_name.as_str())))
            .or_else(|| base_by_reader.get(&(pair.file_path.as_str(), pair.reader.function_name.as_str())))
            .copied();

        if let Some(case) = evaluate_pair(pair, base_pair, &mut used_ids) {
            cases.push(case);
        }
    }
    cases
}

fn evaluate_pair(pair: &PersistencePair, base_pair: Option<&PersistencePair>, used_ids: &mut BTreeSet<String>) -> Option<StudyCase> {
    let should_emit = match &pair.writer.strategy {
        WriteStrategy::DirectWrite => {
            pair.reader.recovery == RecoveryMode::SilentEmpty
                || base_pair.is_some_and(|bp| matches!(bp.writer.strategy, WriteStrategy::AtomicTempRename { .. }))
        }
        WriteStrategy::AtomicWithDirectFallback { .. } => true,
        WriteStrategy::BrokenRename { .. } => true,
        WriteStrategy::AtomicTempRename { .. } => {
            base_pair.is_some_and(|bp| !matches!(bp.writer.strategy, WriteStrategy::AtomicTempRename { .. }))
        }
    };
    if !should_emit {
        return None;
    }

    let direct_sim = simulate_direct_write(&pair.reader.shape, pair.reader.recovery);
    let atomic_sim = simulate_atomic_temp_rename(&pair.reader.shape, pair.reader.recovery);
    let broken_sim = match &pair.writer.strategy {
        WriteStrategy::BrokenRename { rename_dest, .. } => {
            Some(simulate_broken_rename(&pair.reader.shape, pair.reader.recovery, rename_dest))
        }
        _ => None,
    };

    let n = direct_sim.total_bytes;
    let id = unique_id(pair, used_ids);
    let title = format!("{} · {}", pair.store_name, pair.file_path);

    let (status, headline) = build_status_and_headline(pair, base_pair, &direct_sim, &atomic_sim);
    let sites = build_sites(pair);
    let summary_metrics = build_metrics(pair, base_pair, &direct_sim, &atomic_sim, broken_sim.as_ref());
    let observations = build_observations(pair, base_pair, &direct_sim, &atomic_sim, broken_sim.as_ref());
    let alternatives = build_alternatives(pair, &direct_sim, &atomic_sim, broken_sim.as_ref());
    let interactive = build_interactive(pair, &direct_sim, &atomic_sim, broken_sim.as_ref());

    let mut source_digests = vec![(pair.file_path.clone(), pair.source_digest.clone())];
    if let Some(bp) = base_pair
        && bp.source_digest != pair.source_digest
    {
        source_digests.push((format!("{} (base)", bp.file_path), bp.source_digest.clone()));
    }

    Some(StudyCase {
        study: "restart".to_owned(),
        id,
        title,
        headline,
        status,
        scope: "one writer · process exit · byte-prefix truncation + same-fs rename".to_owned(),
        assumptions: vec![
            "Single writer; process terminates immediately after writing k bytes (pending callbacks and finally blocks do not run)."
                .to_owned(),
            "Temporary file and destination reside on the same filesystem for atomic rename(2).".to_owned(),
            "Excludes power loss, kernel writeback reordering, and disk durability after reboot.".to_owned(),
        ],
        source_digests,
        sites,
        summary_metrics,
        input: format!("Initial {} -> Save(\"/b\") ({n} bytes) -> kill after byte k -> reopen -> Save(\"/c\")", direct_sim.old_json),
        observations,
        alternatives,
        interactive: Some(serde_json::to_value(interactive).expect("RestartInteractive serializes")),
        coverage: format!("exhaustive across all {} byte prefixes (0..={n}) + post-rename state", n + 1),
        unknown_reason: None,
    })
}

fn build_status_and_headline(
    pair: &PersistencePair,
    base_pair: Option<&PersistencePair>,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
) -> (StudyStatus, String) {
    let bad = direct.bad_prefixes;
    let total = direct.total_bytes;
    match &pair.writer.strategy {
        WriteStrategy::DirectWrite => {
            if pair.reader.recovery == RecoveryMode::SilentEmpty {
                (
                    StudyStatus::Witness,
                    format!(
                        "All {bad} of {total} partial direct-write prefixes reopen empty and permanently erase \"/a\" on the next Save"
                    ),
                )
            } else {
                (
                    StudyStatus::Witness,
                    format!("All {bad} of {total} partial direct-write prefixes leave corrupt JSON on disk and throw on restart"),
                )
            }
        }
        WriteStrategy::AtomicWithDirectFallback { guard_expr, .. } => {
            if pair.reader.recovery == RecoveryMode::SilentEmpty {
                (
                    StudyStatus::Witness,
                    format!(
                        "Fallback branch when `{guard_expr}` is falsy exposes {bad} partial direct-write prefixes that permanently erase \"/a\" on the next Save"
                    ),
                )
            } else {
                (
                    StudyStatus::Witness,
                    format!(
                        "Fallback branch when `{guard_expr}` is falsy exposes {bad} partial direct-write prefixes that corrupt the store on crash"
                    ),
                )
            }
        }
        WriteStrategy::BrokenRename { rename_dest, .. } => (
            StudyStatus::Witness,
            format!(
                "Atomic rename targets `{rename_dest}` instead of `{}`, failing atomic preservation and losing \"/b\" on reopen",
                pair.reader.target_display
            ),
        ),
        WriteStrategy::AtomicTempRename { .. } => {
            let base_label = base_pair.map_or("base direct write", |bp| strategy_short(&bp.writer.strategy));
            (
                StudyStatus::ExhaustiveWithinScope,
                format!(
                    "Head atomic temp + rename eliminates all {bad} partial-write data-loss prefixes from {base_label} ({} bad prefixes in head)",
                    atomic.bad_prefixes
                ),
            )
        }
    }
}

fn build_sites(pair: &PersistencePair) -> Vec<StudySite> {
    let reader_label = match pair.reader.recovery {
        RecoveryMode::SilentEmpty => match &pair.reader.fallback_excerpt {
            Some(fb) => format!("reader `{}` (silent catch -> empty fallback: {fb})", pair.reader.function_name),
            None => format!("reader `{}` (silent catch -> empty fallback)", pair.reader.function_name),
        },
        RecoveryMode::StrictThrow => format!("reader `{}` (strict JSON.parse)", pair.reader.function_name),
    };
    let writer_label = match &pair.writer.strategy {
        WriteStrategy::DirectWrite => format!("writer `{}` (direct write)", pair.writer.function_name),
        WriteStrategy::AtomicTempRename { .. } => format!("writer `{}` (atomic temp + rename)", pair.writer.function_name),
        WriteStrategy::AtomicWithDirectFallback { .. } => {
            format!("writer `{}` (atomic temp + rename with direct fallback)", pair.writer.function_name)
        }
        WriteStrategy::BrokenRename { .. } => format!("writer `{}` (broken rename destination)", pair.writer.function_name),
    };
    let mut sites = vec![
        StudySite {
            path: pair.reader.site.path.clone(),
            line: pair.reader.site.line,
            column: pair.reader.site.column,
            label: reader_label,
            excerpt: pair.reader.site.excerpt.clone(),
        },
        StudySite {
            path: pair.writer.site.path.clone(),
            line: pair.writer.site.line,
            column: pair.writer.site.column,
            label: writer_label,
            excerpt: pair.writer.site.excerpt.clone(),
        },
    ];
    if let Some(m) = &pair.mutator
        && (m.site.line != pair.reader.site.line || m.site.line != pair.writer.site.line)
    {
        sites.push(StudySite {
            path: m.site.path.clone(),
            line: m.site.line,
            column: m.site.column,
            label: format!("mutator `{}` (read-modify-write)", m.function_name),
            excerpt: m.site.excerpt.clone(),
        });
    }
    sites
}

fn build_metrics(
    pair: &PersistencePair,
    base_pair: Option<&PersistencePair>,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
    broken: Option<&ModeSimulation>,
) -> Vec<(String, String)> {
    let mut metrics = vec![
        ("Target save size".to_owned(), format!("{} bytes", direct.total_bytes)),
        ("Direct-write bad prefixes".to_owned(), format!("{} / {}", direct.bad_prefixes, direct.total_bytes)),
        ("Temp-rename bad prefixes".to_owned(), format!("{} / {}", atomic.bad_prefixes, atomic.total_cuts_checked)),
        (
            "Recovery mode".to_owned(),
            match pair.reader.recovery {
                RecoveryMode::SilentEmpty => "silent empty fallback".to_owned(),
                RecoveryMode::StrictThrow => "strict throw on invalid JSON".to_owned(),
            },
        ),
    ];
    if let Some(b) = broken {
        metrics.push(("Broken-rename preservation".to_owned(), format!("FAILED ({} lost cut)", b.bad_prefixes)));
    }
    if let Some(bp) = base_pair {
        metrics.push(("Base strategy".to_owned(), strategy_short(&bp.writer.strategy).to_owned()));
        metrics.push(("Head strategy".to_owned(), strategy_short(&pair.writer.strategy).to_owned()));
    }
    metrics
}

fn build_observations(
    pair: &PersistencePair,
    base_pair: Option<&PersistencePair>,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
    broken: Option<&ModeSimulation>,
) -> Vec<String> {
    let n = direct.total_bytes;
    let end = direct.bad_range_end.unwrap_or(n.saturating_sub(1));
    let mut obs = Vec::new();

    if let Some(bp) = base_pair {
        obs.push(format!(
            "Diff transition: base used {} -> head uses {}.",
            strategy_short(&bp.writer.strategy),
            strategy_short(&pair.writer.strategy)
        ));
    }

    match pair.reader.recovery {
        RecoveryMode::SilentEmpty => {
            obs.push(format!(
                "Direct write: 0..={end} bytes written ({} bad prefixes) -> restart [] -> Save(\"/c\") -> [\"/c\"] (permanently loses \"/a\").",
                direct.bad_prefixes
            ));
        }
        RecoveryMode::StrictThrow => {
            obs.push(format!(
                "Direct write: 0..={end} bytes written ({} bad prefixes) -> restart throws SyntaxError -> Save(\"/c\") blocked.",
                direct.bad_prefixes
            ));
        }
    }
    obs.push(format!("Direct write: {n} bytes written -> restart [\"/a\",\"/b\"]."));
    obs.push(format!(
        "Atomic temp + rename: 0..={n} temp bytes ({} bad prefixes) -> restart [\"/a\"] -> Save(\"/c\") -> [\"/a\",\"/c\"].",
        atomic.bad_prefixes
    ));
    obs.push("Atomic temp + rename: after rename -> restart [\"/a\",\"/b\"].".to_owned());

    match &pair.writer.strategy {
        WriteStrategy::AtomicWithDirectFallback { guard_expr, .. } => {
            obs.push(format!(
                "Adapter without rename (`{guard_expr}` falsy): exposes the exact same {} bad direct-write prefixes.",
                direct.bad_prefixes
            ));
        }
        WriteStrategy::BrokenRename { reason, .. } => {
            obs.push(format!("Broken rename destination: {reason}."));
            if broken.is_some_and(|b| b.bad_prefixes > 0) {
                obs.push(
                    "After completed Save(\"/b\"), target path still holds [\"/a\"]; \"/b\" is permanently missing on restart.".to_owned(),
                );
            }
        }
        _ => {}
    }

    obs
}

fn build_alternatives(
    pair: &PersistencePair,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
    broken: Option<&ModeSimulation>,
) -> Vec<StudyAlternative> {
    let n = direct.total_bytes;
    let end = direct.bad_range_end.unwrap_or(n.saturating_sub(1));
    let mut alts = Vec::new();

    if let (WriteStrategy::BrokenRename { rename_dest, reason, .. }, Some(b_sim)) = (&pair.writer.strategy, broken) {
        alts.push(StudyAlternative {
            id: "broken-rename".to_owned(),
            label: "Broken rename destination".to_owned(),
            summary: reason.clone(),
            outcome: vec![
                format!("rename writes to {rename_dest}, leaving target `{}` stale", pair.reader.target_display),
                format!("After completed Save(\"/b\"): reopen [\"/a\"] -> permanently loses \"/b\" ({} failed cut)", b_sim.bad_prefixes),
            ],
            code: Some(pair.writer.site.excerpt.clone()),
            highlight: Some(rename_dest.clone()),
            breaks: true,
        });
    }

    let direct_label = match &pair.writer.strategy {
        WriteStrategy::AtomicWithDirectFallback { .. } => "Adapter without rename (direct fallback)",
        _ => "Direct write",
    };
    let direct_outcome = match pair.reader.recovery {
        RecoveryMode::SilentEmpty => vec![
            format!("0..={end} bytes written -> reopen [] -> Save(\"/c\") -> [\"/c\"]"),
            format!("Permanently erases \"/a\" across all {} partial prefixes", direct.bad_prefixes),
        ],
        RecoveryMode::StrictThrow => vec![
            format!("0..={end} bytes written -> reopen throws SyntaxError"),
            format!("Corrupts store across all {} partial prefixes", direct.bad_prefixes),
        ],
    };
    alts.push(StudyAlternative {
        id: "direct".to_owned(),
        label: direct_label.to_owned(),
        summary: format!("{} of {} prefixes lose or corrupt \"/a\"", direct.bad_prefixes, n),
        outcome: direct_outcome,
        code: Some(pair.writer.site.excerpt.clone()),
        highlight: Some(format!("0..={end} bytes")),
        breaks: true,
    });

    alts.push(StudyAlternative {
        id: "atomic".to_owned(),
        label: "Atomic temp + rename".to_owned(),
        summary: format!("0 of {} crash points lose existing records", atomic.total_cuts_checked),
        outcome: vec![
            format!("0..={n} temp bytes -> dest intact -> reopen [\"/a\"] -> Save(\"/c\") -> [\"/a\",\"/c\"]"),
            "After rename(tmp, dest) -> reopen [\"/a\",\"/b\"] -> Save(\"/c\") -> [\"/a\",\"/b\",\"/c\"]".to_owned(),
        ],
        code: None,
        highlight: Some("0 bad prefixes".to_owned()),
        breaks: false,
    });

    alts
}

fn build_interactive(
    pair: &PersistencePair,
    direct: &ModeSimulation,
    atomic: &ModeSimulation,
    broken: Option<&ModeSimulation>,
) -> RestartInteractive {
    let mut modes = Vec::new();
    match &pair.writer.strategy {
        WriteStrategy::BrokenRename { .. } => {
            if let Some(b_sim) = broken {
                modes.push(RestartModeSpec {
                    id: "broken-rename".to_owned(),
                    label: "Broken rename".to_owned(),
                    default: true,
                    cuts: b_sim.cuts.clone(),
                });
            }
            modes.push(RestartModeSpec {
                id: "direct".to_owned(),
                label: "Direct write".to_owned(),
                default: false,
                cuts: direct.cuts.clone(),
            });
            modes.push(RestartModeSpec {
                id: "atomic".to_owned(),
                label: "Atomic temp + rename".to_owned(),
                default: false,
                cuts: atomic.cuts.clone(),
            });
        }
        WriteStrategy::AtomicTempRename { .. } => {
            modes.push(RestartModeSpec {
                id: "direct".to_owned(),
                label: "Direct write".to_owned(),
                default: false,
                cuts: direct.cuts.clone(),
            });
            modes.push(RestartModeSpec {
                id: "atomic".to_owned(),
                label: "Atomic temp + rename".to_owned(),
                default: true,
                cuts: atomic.cuts.clone(),
            });
        }
        WriteStrategy::DirectWrite | WriteStrategy::AtomicWithDirectFallback { .. } => {
            modes.push(RestartModeSpec {
                id: "direct".to_owned(),
                label: "Direct write".to_owned(),
                default: true,
                cuts: direct.cuts.clone(),
            });
            modes.push(RestartModeSpec {
                id: "atomic".to_owned(),
                label: "Atomic temp + rename".to_owned(),
                default: false,
                cuts: atomic.cuts.clone(),
            });
        }
    }
    RestartInteractive { kind: "restart", total_bytes: direct.total_bytes, modes }
}

fn strategy_short(strategy: &WriteStrategy) -> &'static str {
    match strategy {
        WriteStrategy::DirectWrite => "direct write",
        WriteStrategy::AtomicTempRename { .. } => "atomic temp + rename",
        WriteStrategy::AtomicWithDirectFallback { .. } => "atomic temp + rename with direct fallback",
        WriteStrategy::BrokenRename { .. } => "broken rename destination",
    }
}

fn unique_id(pair: &PersistencePair, used: &mut BTreeSet<String>) -> String {
    let base = format!("restart-{}-{}", slug(&pair.file_path), slug(&pair.store_name));
    if used.insert(base.clone()) {
        return base;
    }
    let with_line = format!("{base}-l{}", pair.writer.site.line);
    if used.insert(with_line.clone()) {
        return with_line;
    }
    let mut n = 2usize;
    loop {
        let candidate = format!("{with_line}-{n}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        n += 1;
    }
}

fn slug(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_dash = false;
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
            prev_dash = false;
        } else if !prev_dash && !out.is_empty() {
            out.push('-');
            prev_dash = true;
        }
    }
    out.trim_end_matches('-').to_owned()
}
