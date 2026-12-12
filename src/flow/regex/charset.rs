//! Sets of characters as sorted ranges, the class escapes, case folding, and the partition of a
//! pattern's sets into atoms: the classes of characters that no set of the pattern tells apart.

/// The characters `$` and `^` stop at with the `m` flag, and `.` skips without the `s` flag.
pub const LINE_TERMINATORS: [u32; 4] = [0x0A, 0x0D, 0x2028, 0x2029];

/// Code units without the `u` flag, code points with it, as sorted, disjoint, non-adjacent ranges.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Set(Vec<(u32, u32)>);

impl Set {
    pub fn of(ranges: impl IntoIterator<Item = (u32, u32)>) -> Set {
        let mut ranges: Vec<(u32, u32)> = ranges.into_iter().filter(|(lo, hi)| lo <= hi).collect();
        ranges.sort_unstable();
        let mut out: Vec<(u32, u32)> = Vec::with_capacity(ranges.len());
        for (lo, hi) in ranges {
            match out.last_mut() {
                Some(last) if lo <= last.1.saturating_add(1) => last.1 = last.1.max(hi),
                _ => out.push((lo, hi)),
            }
        }
        Set(out)
    }

    pub fn char(c: u32) -> Set {
        Set(vec![(c, c)])
    }

    pub fn union(&self, other: &Set) -> Set {
        Set::of(self.0.iter().chain(&other.0).copied())
    }

    /// Every character up to `max` that is not in the set.
    pub fn negate(&self, max: u32) -> Set {
        let mut out = Vec::new();
        let mut next = 0;
        for &(lo, hi) in &self.0 {
            if lo > next {
                out.push((next, lo - 1));
            }
            next = hi + 1;
        }
        if next <= max {
            out.push((next, max));
        }
        Set(out)
    }

    pub fn contains(&self, c: u32) -> bool {
        let i = self.0.partition_point(|&(_, hi)| hi < c);
        self.0.get(i).is_some_and(|&(lo, _)| lo <= c)
    }

    /// The set with every character's other cases added, as the `i` flag compares them.
    pub fn fold_case(&self, max: u32) -> Set {
        let mut extra = Vec::new();
        for &(lo, hi) in &self.0 {
            // A range this wide holds both cases of what it covers; folding it would only cost time.
            if hi - lo > 0x2000 {
                continue;
            }
            for c in (lo..=hi).filter_map(char::from_u32) {
                for other in [single(c.to_lowercase()), single(c.to_uppercase())].into_iter().flatten() {
                    if other as u32 <= max && other != c {
                        extra.push((other as u32, other as u32));
                    }
                }
            }
        }
        Set::of(self.0.iter().copied().chain(extra))
    }
}

fn single(mut chars: impl Iterator<Item = char>) -> Option<char> {
    let first = chars.next()?;
    chars.next().is_none().then_some(first)
}

pub fn digit() -> Set {
    Set::of([(0x30, 0x39)])
}

pub fn word() -> Set {
    Set::of([(0x30, 0x39), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A)])
}

/// `\s`: the white space and line terminators of the language.
pub fn space() -> Set {
    Set::of([
        (0x09, 0x0D),
        (0x20, 0x20),
        (0xA0, 0xA0),
        (0x1680, 0x1680),
        (0x2000, 0x200A),
        (0x2028, 0x2029),
        (0x202F, 0x202F),
        (0x205F, 0x205F),
        (0x3000, 0x3000),
        (0xFEFF, 0xFEFF),
    ])
}

/// `\p{…}` for the properties the standard library can answer; `None` for any other.
pub fn property(name: &str, max: u32) -> Option<Set> {
    let test: fn(char) -> bool = match name {
        "L" | "Letter" | "Alphabetic" | "Alpha" => char::is_alphabetic,
        "Lu" | "Uppercase_Letter" | "Uppercase" | "Upper" => char::is_uppercase,
        "Ll" | "Lowercase_Letter" | "Lowercase" | "Lower" => char::is_lowercase,
        "N" | "Number" => char::is_numeric,
        "White_Space" | "space" => char::is_whitespace,
        _ => return None,
    };
    let mut ranges = Vec::new();
    let mut open: Option<u32> = None;
    for c in 0..=max + 1 {
        let hit = c <= max && char::from_u32(c).is_some_and(test);
        match (hit, open) {
            (true, None) => open = Some(c),
            (false, Some(lo)) => {
                ranges.push((lo, c - 1));
                open = None;
            }
            _ => {}
        }
    }
    Some(Set(ranges))
}

pub fn is_word(c: u32) -> bool {
    matches!(c, 0x30..=0x39 | 0x41..=0x5A | 0x5F | 0x61..=0x7A)
}

/// A set of atoms of one `Alphabet`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Atoms(Vec<u64>);

impl Atoms {
    pub fn has(&self, atom: usize) -> bool {
        self.0[atom / 64] >> (atom % 64) & 1 == 1
    }

    pub fn and(&self, other: &Atoms) -> Atoms {
        Atoms(self.0.iter().zip(&other.0).map(|(a, b)| a & b).collect())
    }

    pub fn first(&self) -> Option<usize> {
        self.0.iter().enumerate().find(|(_, word)| **word != 0).map(|(i, word)| i * 64 + word.trailing_zeros() as usize)
    }
}

/// The pattern's characters cut into atoms: each set of the pattern is a union of atoms, and every
/// character of one atom is matched by the same sets.
pub struct Alphabet {
    /// The first character of each elementary interval, sorted, and the atom it belongs to.
    starts: Vec<u32>,
    atom_of: Vec<usize>,
    /// One character per atom, the most readable in a witness.
    reps: Vec<u32>,
}

impl Alphabet {
    pub fn new(sets: &[&Set], max: u32) -> Alphabet {
        let mut cuts: Vec<u32> = vec![0];
        for set in sets {
            for &(lo, hi) in &set.0 {
                cuts.push(lo);
                if hi < max {
                    cuts.push(hi + 1);
                }
            }
        }
        cuts.sort_unstable();
        cuts.dedup();
        let mut signatures: Vec<Vec<bool>> = Vec::new();
        let mut atom_of = Vec::with_capacity(cuts.len());
        for &start in &cuts {
            let signature: Vec<bool> = sets.iter().map(|s| s.contains(start)).collect();
            let atom = signatures.iter().position(|s| *s == signature).unwrap_or_else(|| {
                signatures.push(signature);
                signatures.len() - 1
            });
            atom_of.push(atom);
        }
        let mut reps: Vec<Option<u32>> = vec![None; signatures.len()];
        for (i, &start) in cuts.iter().enumerate() {
            let end = cuts.get(i + 1).map_or(max, |next| next - 1);
            let best = readable(start, end);
            let rep = &mut reps[atom_of[i]];
            if rep.is_none_or(|r| rank(best) < rank(r)) {
                *rep = Some(best);
            }
        }
        Alphabet { starts: cuts, atom_of, reps: reps.into_iter().map(|r| r.unwrap_or(0)).collect() }
    }

    pub fn len(&self) -> usize {
        self.reps.len()
    }

    pub fn atom(&self, c: u32) -> usize {
        let i = self.starts.partition_point(|&s| s <= c) - 1;
        self.atom_of[i]
    }

    pub fn rep(&self, atom: usize) -> u32 {
        self.reps[atom]
    }

    pub fn atoms(&self, set: &Set) -> Atoms {
        let mut words = vec![0u64; self.len().div_ceil(64)];
        for (i, &start) in self.starts.iter().enumerate() {
            if set.contains(start) {
                let atom = self.atom_of[i];
                words[atom / 64] |= 1 << (atom % 64);
            }
        }
        Atoms(words)
    }
}

/// The most readable character of `start..=end`.
fn readable(start: u32, end: u32) -> u32 {
    [(0x61, 0x7A), (0x41, 0x5A), (0x30, 0x39), (0x21, 0x7E), (0x20, 0x20)]
        .into_iter()
        .find_map(|(lo, hi)| (start.max(lo) <= end.min(hi)).then_some(start.max(lo)))
        .unwrap_or(start)
}

fn rank(c: u32) -> u32 {
    match c {
        0x61..=0x7A => 0,
        0x41..=0x5A => 1,
        0x30..=0x39 => 2,
        0x21..=0x7E => 3,
        0x20 => 4,
        _ => 5,
    }
}
