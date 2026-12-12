//! Finds code that appears in several places: every function body with elements (those of
//! `Source` files) is a sequence of statement elements, and a suffix array over all of them, with its LCP array, gives
//! every repeated run at every offset. Repeats that agree under a one-to-one renaming of locals
//! become clone classes.

use crate::finding::Span;
use crate::model::{CloneClass, CloneMember, Element, FileFacts, FunctionId};
use std::collections::{BTreeMap, BTreeSet};

/// A run shorter than this is not a clone.
pub const MIN_ELEMENTS: usize = 6;
/// Elements of a run that branch, loop, call or assign.
const MIN_WEIGHT: usize = 4;
/// Two copies are a class only as whole bodies; a fragment needs three (the three-site rule).
const MIN_FRAGMENT_COPIES: usize = 3;

struct Unit<'p> {
    function: FunctionId,
    elements: &'p [Element],
}

pub fn classes(files: &[FileFacts], functions: &[(usize, usize)]) -> Vec<CloneClass> {
    let units: Vec<Unit> = functions
        .iter()
        .enumerate()
        .map(|(id, (file, index))| Unit { function: id, elements: &files[*file].functions[*index].elements })
        .filter(|u| u.elements.len() >= MIN_ELEMENTS)
        .collect();
    // One symbol per distinct element hash, then a separator of its own after each unit.
    let mut alphabet: Vec<u64> = units.iter().flat_map(|u| u.elements.iter().map(|e| e.hash)).collect();
    alphabet.sort_unstable();
    alphabet.dedup();
    let mut text: Vec<u32> = Vec::new();
    let mut at: Vec<(usize, usize)> = Vec::new();
    for (index, unit) in units.iter().enumerate() {
        for (offset, element) in unit.elements.iter().enumerate() {
            text.push(alphabet.binary_search(&element.hash).expect("every hash is in the alphabet") as u32);
            at.push((index, offset));
        }
        text.push((alphabet.len() + index) as u32);
        at.push((index, usize::MAX));
    }
    let sa = suffix_array(&text);
    let lcp = lcp_array(&text, &sa);
    let mut seen: BTreeSet<Vec<(usize, usize)>> = BTreeSet::new();
    let mut out = Vec::new();
    for (length, positions) in intervals(&sa, &lcp, MIN_ELEMENTS) {
        let left_extends = positions.iter().all(|p| *p > 0 && text[*p - 1] == text[positions[0] - 1]);
        if left_extends {
            continue;
        }
        let mut occurrences: Vec<(usize, usize)> = positions.iter().map(|p| at[*p]).collect();
        occurrences.sort_unstable();
        occurrences.dedup_by(|b, a| a.0 == b.0 && b.1 < a.1 + length);
        for group in renamings(&units, occurrences, length) {
            if !is_class(&units, &group, length) || !seen.insert(group.clone()) {
                continue;
            }
            let first = &units[group[0].0].elements[group[0].1..group[0].1 + length];
            let content = xxhash_rust::xxh3::xxh3_64(&first.iter().flat_map(|e| e.hash.to_le_bytes()).collect::<Vec<u8>>());
            let members = group
                .iter()
                .map(|(unit, start)| {
                    let elements = &units[*unit].elements[*start..*start + length];
                    CloneMember { function: units[*unit].function, start: *start, span: covering(elements) }
                })
                .collect();
            out.push(CloneClass { content, length, members });
        }
    }
    out.sort_by_key(|c| (c.members[0].function, c.members[0].start));
    out
}

fn covering(elements: &[Element]) -> Span {
    let (first, last) = (elements[0].span, elements[elements.len() - 1].span);
    Span { end: last.end, ..first }
}

/// Splits occurrences into groups whose locals map one to one onto the first member's.
fn renamings(units: &[Unit], mut occurrences: Vec<(usize, usize)>, length: usize) -> Vec<Vec<(usize, usize)>> {
    let mut groups = Vec::new();
    while !occurrences.is_empty() {
        let lead = occurrences[0];
        let (group, rest) = occurrences.into_iter().partition(|o| bijective(units, lead, *o, length));
        groups.push(group);
        occurrences = rest;
    }
    groups
}

fn bijective(units: &[Unit], (ua, sa): (usize, usize), (ub, sb): (usize, usize), length: usize) -> bool {
    let a = units[ua].elements[sa..sa + length].iter().flat_map(|e| &e.locals);
    let b = units[ub].elements[sb..sb + length].iter().flat_map(|e| &e.locals);
    let (mut forward, mut backward) = (BTreeMap::new(), BTreeMap::new());
    a.zip(b).all(|(x, y)| *forward.entry(x).or_insert(y) == y && *backward.entry(y).or_insert(x) == x)
}

fn is_class(units: &[Unit], group: &[(usize, usize)], length: usize) -> bool {
    let (unit, start) = group[0];
    let weight = units[unit].elements[start..start + length].iter().filter(|e| e.weighted).count();
    let whole = |(unit, start): &(usize, usize)| *start == 0 && units[*unit].elements.len() == length;
    // Consecutive runs of one body are a table of similar statements, not copies.
    let tiles = group.iter().all(|(u, _)| *u == unit) && group.windows(2).all(|w| w[1].1 == w[0].1 + length);
    weight >= MIN_WEIGHT
        && !tiles
        && match group.len() {
            0 | 1 => false,
            2 => group.iter().all(whole),
            _ => group.len() >= MIN_FRAGMENT_COPIES,
        }
}

/// Prefix doubling: suffixes sorted by their first 2^k symbols until every rank is distinct.
fn suffix_array(text: &[u32]) -> Vec<usize> {
    let n = text.len();
    let mut sa: Vec<usize> = (0..n).collect();
    let mut rank: Vec<usize> = text.iter().map(|c| *c as usize).collect();
    let mut next = vec![0; n];
    let mut k = 1;
    if n == 0 {
        return sa;
    }
    loop {
        let key = |i: usize| (rank[i], rank.get(i + k).map_or(0, |r| r + 1));
        sa.sort_unstable_by_key(|i| key(*i));
        next[sa[0]] = 0;
        for w in 1..n {
            next[sa[w]] = next[sa[w - 1]] + usize::from(key(sa[w - 1]) < key(sa[w]));
        }
        std::mem::swap(&mut rank, &mut next);
        if rank[sa[n - 1]] == n - 1 {
            break;
        }
        k *= 2;
    }
    sa
}

/// Kasai: `lcp[i]` is the common prefix of the suffixes at `sa[i - 1]` and `sa[i]`.
fn lcp_array(text: &[u32], sa: &[usize]) -> Vec<usize> {
    let n = text.len();
    let mut rank = vec![0; n];
    for (i, s) in sa.iter().enumerate() {
        rank[*s] = i;
    }
    let mut lcp = vec![0; n];
    let mut h = 0;
    for i in 0..n {
        if rank[i] == 0 {
            h = 0;
            continue;
        }
        let j = sa[rank[i] - 1];
        while i + h < n && j + h < n && text[i + h] == text[j + h] {
            h += 1;
        }
        lcp[rank[i]] = h;
        h = h.saturating_sub(1);
    }
    lcp
}

/// Every LCP interval at least `min` long: the shared length and the suffixes that share it.
fn intervals(sa: &[usize], lcp: &[usize], min: usize) -> Vec<(usize, Vec<usize>)> {
    let mut out = Vec::new();
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
    for i in 1..=sa.len() {
        let current = lcp.get(i).copied().unwrap_or(0);
        let mut lb = i - 1;
        while current < stack.last().expect("the bottom interval stays").0 {
            let (length, start) = stack.pop().expect("checked above");
            if length >= min {
                out.push((length, sa[start..i].to_vec()));
            }
            lb = start;
        }
        if current > stack.last().expect("the bottom interval stays").0 {
            stack.push((current, lb));
        }
    }
    out
}

/// Pairs of functions of eight or more elements whose element multisets overlap by `MIN_SIMILARITY`
/// (Jaccard), with the overlap.
pub fn near_duplicates(files: &[FileFacts], functions: &[(usize, usize)]) -> Vec<(FunctionId, FunctionId, f64)> {
    const MIN_NEAR_ELEMENTS: usize = 8;
    const MIN_SIMILARITY: f64 = 0.8;
    // An element this common says nothing about two functions being alike.
    const MAX_FUNCTIONS_PER_HASH: usize = 50;
    let bags: BTreeMap<FunctionId, Vec<u64>> = functions
        .iter()
        .enumerate()
        .filter(|(_, (file, index))| files[*file].functions[*index].elements.len() >= MIN_NEAR_ELEMENTS)
        .map(|(id, (file, index))| {
            let mut hashes: Vec<u64> = files[*file].functions[*index].elements.iter().map(|e| e.hash).collect();
            hashes.sort_unstable();
            (id, hashes)
        })
        .collect();
    let mut index: BTreeMap<u64, BTreeSet<FunctionId>> = BTreeMap::new();
    for (id, hashes) in &bags {
        for hash in hashes {
            index.entry(*hash).or_default().insert(*id);
        }
    }
    let mut pairs: BTreeSet<(FunctionId, FunctionId)> = BTreeSet::new();
    for holders in index.values().filter(|h| h.len() <= MAX_FUNCTIONS_PER_HASH) {
        let holders: Vec<FunctionId> = holders.iter().copied().collect();
        for (i, a) in holders.iter().enumerate() {
            pairs.extend(holders[i + 1..].iter().map(|b| (*a, *b)));
        }
    }
    pairs
        .into_iter()
        .map(|(a, b)| (a, b, jaccard(&bags[&a], &bags[&b])))
        .filter(|(_, _, similarity)| *similarity >= MIN_SIMILARITY)
        .collect()
}

/// Multiset Jaccard similarity of two sorted lists.
fn jaccard(a: &[u64], b: &[u64]) -> f64 {
    let (mut i, mut j, mut shared) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                shared += 1;
                i += 1;
                j += 1;
            }
        }
    }
    shared as f64 / (a.len() + b.len() - shared) as f64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_suffix_array_and_lcp_find_every_repeat() {
        let text = [1, 2, 3, 1, 2, 3, 9, 1, 2, 3, 10];
        let sa = suffix_array(&text);
        let mut naive: Vec<usize> = (0..text.len()).collect();
        naive.sort_by_key(|i| text[*i..].to_vec());
        assert_eq!(sa, naive);
        let lcp = lcp_array(&text, &sa);
        let mut found: Vec<(usize, Vec<usize>)> = intervals(&sa, &lcp, 3)
            .into_iter()
            .map(|(l, mut p)| {
                (l, {
                    p.sort();
                    p
                })
            })
            .collect();
        found.sort();
        assert_eq!(found, [(3, vec![0, 3, 7])]);
    }

    #[test]
    fn jaccard_counts_repeated_elements() {
        assert_eq!(jaccard(&[1, 1, 2], &[1, 2, 2]), 0.5);
        assert_eq!(jaccard(&[1, 2, 3, 4], &[1, 2, 3, 4]), 1.0);
    }
}
