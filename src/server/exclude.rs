//! The key prefixes a plain disk keeps out of, as a trie of names, and where the trie's
//! directories sit in the disk's tree. A key, or one op of a commit, is checked in time that
//! grows with its depth, not with how many prefixes there are: a disk may exclude thousands.
//! A pattern is a prefix whose names may hold stars and sets of characters (`Name`), so it also hides
//! what nobody knows of yet. One directory may then stand for several nodes of the trie.

use super::table::{LogOp, Refusal, Table};
use crate::proto::{Ino, Kind, Op, ROOT_INO};
use std::collections::BTreeMap;
use std::sync::Arc;

/// The most bytes a name has, so the most often one character of a pattern repeats.
const NAME_BYTES: usize = 255;

/// The excluded prefixes. Node 0 is the root; `terminal` marks a prefix's own directory.
#[derive(Debug, Default)]
pub struct Prefixes {
    nodes: Vec<Node>,
    patterns: Vec<String>,
}

/// Where the directories of `prefixes` are in one table: the nodes each stands for, by inode.
/// The map is persistent, so a commit's trial copy is cheap.
#[derive(Clone, Debug)]
pub struct Placed {
    prefixes: Arc<Prefixes>,
    at: imbl::HashMap<Ino, Vec<usize>>,
}

#[derive(Debug, Default)]
struct Node {
    children: BTreeMap<Vec<u8>, usize>,
    /// Children by what their name looks like.
    like: Vec<(Name, usize)>,
    terminal: bool,
    /// Made for a pattern.
    ruled: bool,
}

/// One name of a pattern: the runs of characters between its stars. A star stands for any characters
/// or none, `[0-9a-f]` for one of a set, `{n}` after either a set or a character for n of it, and
/// anything else for itself.
#[derive(Debug)]
struct Name {
    runs: Vec<Vec<(ByteSet, usize)>>,
}

/// The bytes that fit one place of a name.
#[derive(Clone, Copy, Debug, Default)]
struct ByteSet([u64; 4]);

impl ByteSet {
    fn of(from: u8, to: u8) -> ByteSet {
        let mut set = ByteSet::default();
        for byte in from..=to {
            set.0[usize::from(byte >> 6)] |= 1 << (byte & 63);
        }

        set
    }

    fn has(&self, byte: u8) -> bool {
        self.0[usize::from(byte >> 6)] >> (byte & 63) & 1 == 1
    }

    /// The set `[...]` that `chars` stands behind the `[` of: letters, digits, `_`, `.` and ranges of
    /// them, and `-` at the end.
    fn parse(chars: &mut std::iter::Peekable<std::str::Chars>) -> Option<ByteSet> {
        let plain = |char: char| char.is_ascii_alphanumeric() || "_.".contains(char);
        let mut set = ByteSet::default();
        loop {
            let (from, to) = match chars.next()? {
                '-' if chars.peek() == Some(&']') => ('-', '-'),
                from if plain(from) => match chars.next_if_eq(&'-') {
                    Some(_) if chars.peek() == Some(&']') => {
                        set = set.or(ByteSet::of(b'-', b'-'));
                        (from, from)
                    }
                    Some(_) => (from, chars.next().filter(|to| plain(*to) && from <= *to)?),
                    None => (from, from),
                },
                _ => return None,
            };
            set = set.or(ByteSet::of(from as u8, to as u8));
            if chars.next_if_eq(&']').is_some() {
                return Some(set);
            }
        }
    }

    fn or(self, other: ByteSet) -> ByteSet {
        ByteSet(std::array::from_fn(|at| self.0[at] | other.0[at]))
    }
}

impl Name {
    /// None for what can match no name, or says something this does not know.
    fn parse(name: &str) -> Option<Name> {
        let mut runs = vec![Vec::new()];
        let mut chars = name.chars().peekable();
        let mut starred = false;
        while let Some(char) = chars.next() {
            let star = char == '*';
            if star && starred {
                return None;
            }
            starred = star;
            let run = runs.last_mut()?;
            match char {
                '*' => {
                    runs.push(Vec::new());
                    continue;
                }
                '[' => run.push((ByteSet::parse(&mut chars)?, 1)),
                '\\' | '^' | '$' | '|' | '?' | '+' | '(' | ')' | ']' | '{' | '}' => return None,
                char if char.is_ascii_control() => return None,
                char => {
                    let mut bytes = [0; 4];
                    let bytes = char.encode_utf8(&mut bytes).bytes();
                    run.extend(bytes.map(|byte| (ByteSet::of(byte, byte), 1)));
                }
            }
            if char.is_ascii() && chars.next_if_eq(&'{').is_some() {
                let digits: String =
                    std::iter::from_fn(|| chars.next_if(char::is_ascii_digit)).collect();
                chars.next_if_eq(&'}')?;
                run.last_mut()?.1 = digits.parse().ok().filter(|times| *times > 0)?;
            }
        }
        let name = Name { runs: runs };
        let least: usize = name.runs.iter().map(|run| length(run)).sum();
        let nothing = least == 0 && name.runs.len() == 1;
        let dots = |dots: &&str| name.runs.len() == 1 && name.matches(dots.as_bytes());

        (least <= NAME_BYTES && !nothing && ![".", ".."].iter().any(|name| dots(&name)))
            .then_some(name)
    }

    fn matches(&self, name: &[u8]) -> bool {
        let (Some(first), Some(last)) = (self.runs.first(), self.runs.last()) else {
            return false;
        };
        if self.runs.len() == 1 {
            return length(first) == name.len() && fits(first, name);
        }
        let mut at = length(first);
        let end = name.len().checked_sub(length(last));
        let Some(end) = end.filter(|end| at <= *end && fits(first, name)) else {
            return false;
        };
        // The leftmost place of each run between two stars leaves the most for the rest.
        for run in &self.runs[1..self.runs.len() - 1] {
            let mut places = at..=end.saturating_sub(length(run));
            match places.find(|place| fits(run, &name[*place..end])) {
                Some(place) => at = place + length(run),
                None => return false,
            }
        }

        at <= end && fits(last, &name[end..])
    }
}

/// True for a pattern `Prefixes::new` can take: names (`Name`) such as `*` and `tmp-[0-9a-f]{8}`, each
/// followed by a `/`.
pub fn is_pattern(pattern: &str) -> bool {
    let names = pattern.strip_suffix('/');

    names.is_some_and(|names| names.split('/').all(|name| Name::parse(name).is_some()))
}

/// What `patterns` say below the directory at `names`, for a mount that has it as its root.
pub fn below(patterns: &[String], names: &[&str]) -> Vec<String> {
    let rest = |pattern: &String| {
        let mut like = pattern.trim_end_matches('/').split('/');
        for name in names {
            match like.next().map(Name::parse) {
                Some(Some(like)) if like.matches(name.as_bytes()) => {}
                // It ends above: all of this directory is hidden.
                None => return Some("*/".to_string()),
                Some(_) => return None,
            }
        }
        let rest: Vec<&str> = like.collect();

        Some(match rest.is_empty() {
            true => "*/".to_string(),
            false => format!("{}/", rest.join("/")),
        })
    };

    patterns.iter().filter_map(rest).collect()
}

impl Prefixes {
    /// The trie of `exclude`, each entry a key prefix such as `a/` or `chat/k1/`, and of
    /// `patterns`, which `is_pattern` took.
    pub fn new(exclude: &[String], patterns: &[String]) -> Prefixes {
        let mut prefixes = Prefixes {
            nodes: vec![Node::default()],
            patterns: patterns.to_vec(),
        };
        for entry in exclude {
            let mut node = 0;
            for name in entry.trim_end_matches('/').split('/') {
                node = match prefixes.nodes[node].children.get(name.as_bytes()) {
                    Some(child) => *child,
                    None => {
                        let child = prefixes.grow();
                        prefixes.nodes[node]
                            .children
                            .insert(name.as_bytes().to_vec(), child);
                        child
                    }
                };
            }
            prefixes.nodes[node].terminal = true;
        }
        for pattern in patterns {
            let mut node = 0;
            for name in pattern.trim_end_matches('/').split('/') {
                let Some(name) = Name::parse(name) else {
                    break;
                };
                let child = prefixes.grow();
                prefixes.nodes[child].ruled = true;
                prefixes.nodes[node].like.push((name, child));
                node = child;
            }
            prefixes.nodes[node].terminal = true;
        }

        prefixes
    }

    /// True when `key` is a prefix's own directory key or lies below one.
    pub fn hides(&self, key: &str) -> bool {
        self.hidden(key).is_some()
    }

    /// The outermost directory that hides `key`, when it is hidden, and whether that takes a
    /// pattern: no prefix names the directory.
    pub fn hidden<'a>(&self, key: &'a str) -> Option<(&'a str, bool)> {
        let mut nodes = vec![0];
        let mut end = 0;
        for name in key.split('/') {
            nodes = self.step(&nodes, name.as_bytes());
            end += name.len();
            if self.ends(&nodes) {
                let named = |node: &usize| self.nodes[*node].terminal && !self.nodes[*node].ruled;
                return Some((&key[..end], !nodes.iter().any(named)));
            }
            if nodes.is_empty() {
                return None;
            }
            end += 1;
        }

        None
    }

    /// The patterns it was made of.
    pub fn patterns(&self) -> &[String] {
        &self.patterns
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.len() == 1
    }

    /// True when one of `nodes` is a prefix's own directory.
    pub fn ends(&self, nodes: &[usize]) -> bool {
        nodes.iter().any(|node| self.nodes[*node].terminal)
    }

    fn grow(&mut self) -> usize {
        self.nodes.push(Node::default());

        self.nodes.len() - 1
    }

    /// The nodes that the entry `name` of a directory at `nodes` stands for. The root is at node 0.
    pub fn step(&self, nodes: &[usize], name: &[u8]) -> Vec<usize> {
        let nodes = nodes.iter().map(|node| &self.nodes[*node]);

        nodes
            .flat_map(|node| {
                let like = node.like.iter().filter(|(like, _)| like.matches(name));
                node.children
                    .get(name)
                    .into_iter()
                    .chain(like.map(|(_, child)| child))
            })
            .copied()
            .collect()
    }

    /// The entries of directory `dir`, which is at `nodes`, that stand for a node, each with its
    /// nodes. Only a pattern needs a look at every entry.
    pub fn below<'a>(
        &self,
        nodes: &[usize],
        table: &'a Table,
        dir: Ino,
    ) -> Vec<(&'a [u8], Ino, Vec<usize>)> {
        let Ok(entries) = table.dir(dir) else {
            return Vec::new();
        };
        let found = |(name, ino): (&'a Vec<u8>, &Ino)| {
            let nodes = self.step(nodes, name);

            (!nodes.is_empty()).then_some((name.as_slice(), *ino, nodes))
        };
        if nodes.iter().any(|node| !self.nodes[*node].like.is_empty()) {
            return entries.iter().filter_map(found).collect();
        }
        let names = nodes
            .iter()
            .flat_map(|node| self.nodes[*node].children.keys());

        names
            .filter_map(|name| entries.get_key_value(name))
            .filter_map(found)
            .collect()
    }
}

impl Placed {
    /// Finds the prefixes' directories in `table`.
    pub fn new(prefixes: Arc<Prefixes>, table: &Table) -> Placed {
        let mut placed = Placed {
            prefixes: prefixes,
            at: imbl::HashMap::new(),
        };
        placed.bind(vec![0], ROOT_INO, table, &mut Vec::new());

        placed
    }

    /// Refuses `op` on `table` when it makes a name at or below an excluded prefix; an empty
    /// directory at a prefix itself may be made, as a mount point.
    pub fn check(&self, table: &Table, op: &LogOp) -> Result<(), Refusal> {
        for (parent, name, empty_dir) in names_changed(op).0 {
            let mut at = Some(parent);
            while let Some(dir) = at {
                if self.prefixes.ends(self.nodes_at(dir)) {
                    return Err(refused());
                }
                at = table.parent(dir);
            }
            let nodes = self.prefixes.step(self.nodes_at(parent), name);
            if self.prefixes.ends(&nodes) && !empty_dir {
                return Err(refused());
            }
        }

        Ok(())
    }

    /// True for an op that may move a prefix's directory, so that `follow` has to see it.
    pub fn moves(&self, op: &LogOp) -> bool {
        let mut changed = names_changed(op).1.into_iter();

        changed.any(|(dir, name)| !self.prefixes.step(self.nodes_at(dir), name).is_empty())
    }

    /// Moves the placement along with `op`, which turned `before` into `after`. Refuses an op
    /// that put a directory with entries, or anything but a directory, in a prefix's place, as a
    /// rename of a directory above it can.
    pub fn follow(&mut self, op: &LogOp, before: &Table, after: &Table) -> Result<(), Refusal> {
        let changed = names_changed(op).1.into_iter();
        let changed: Vec<(Ino, &[u8], Vec<usize>)> = changed
            .map(|(dir, name)| (dir, name, self.prefixes.step(self.nodes_at(dir), name)))
            .filter(|(.., nodes)| !nodes.is_empty())
            .collect();
        let (mut old, mut new) = (Vec::new(), Vec::new());
        for (dir, name, _) in &changed {
            if let Some(ino) = dir_entry(before, *dir, name) {
                self.unbind(ino, before, &mut old);
            }
        }
        for (dir, name, nodes) in changed {
            if let Some(ino) = dir_entry(after, dir, name) {
                self.bind(nodes, ino, after, &mut new);
            }
        }
        let prefixes = &self.prefixes;
        let moved = new.iter().filter(|bound| !old.contains(bound));
        for (ino, nodes) in moved {
            let filled =
                prefixes.ends(nodes) && after.dir(*ino).is_ok_and(|entries| !entries.is_empty());
            let blocked = || {
                let mut below = prefixes.below(nodes, after, *ino).into_iter();
                below.any(|(name, _, nodes)| {
                    prefixes.ends(&nodes) && dir_entry(after, *ino, name).is_none()
                })
            };
            if filled || blocked() {
                return Err(refused());
            }
        }

        Ok(())
    }

    /// True while this placement was made for `prefixes`.
    pub fn is_for(&self, prefixes: &Arc<Prefixes>) -> bool {
        Arc::ptr_eq(&self.prefixes, prefixes)
    }

    /// Places directory `ino` at `nodes` and the directories below it, noting each binding.
    fn bind(
        &mut self,
        nodes: Vec<usize>,
        ino: Ino,
        table: &Table,
        bound: &mut Vec<(Ino, Vec<usize>)>,
    ) {
        for (_, below, nodes) in self.prefixes.clone().below(&nodes, table, ino) {
            if table.dir(below).is_ok() {
                self.bind(nodes, below, table, bound);
            }
        }
        self.at.insert(ino, nodes.clone());
        bound.push((ino, nodes));
    }

    fn nodes_at(&self, ino: Ino) -> &[usize] {
        self.at.get(&ino).map_or(&[], Vec::as_slice)
    }

    /// Takes directory `ino` of `table` and everything below it out of the placement, noting each
    /// binding.
    fn unbind(&mut self, ino: Ino, table: &Table, unbound: &mut Vec<(Ino, Vec<usize>)>) {
        let Some(nodes) = self.at.remove(&ino) else {
            return;
        };
        for (_, below, _) in self.prefixes.clone().below(&nodes, table, ino) {
            self.unbind(below, table, unbound);
        }
        unbound.push((ino, nodes));
    }
}

/// How many bytes `run` takes.
fn length(run: &[(ByteSet, usize)]) -> usize {
    run.iter().map(|(_, times)| times).sum()
}

/// True when `bytes` starts with `run`.
fn fits(run: &[(ByteSet, usize)], bytes: &[u8]) -> bool {
    let sets = run
        .iter()
        .flat_map(|(set, times)| std::iter::repeat_n(set, *times));

    length(run) <= bytes.len() && sets.zip(bytes).all(|(set, byte)| set.has(*byte))
}

fn refused() -> Refusal {
    Refusal::new(libc::EACCES, "that path belongs to another disk")
}

/// The directory named `name` in directory `dir`, if there is one.
fn dir_entry(table: &Table, dir: Ino, name: &[u8]) -> Option<Ino> {
    let ino = *table.dir(dir).ok()?.get(name)?;

    table.dir(ino).is_ok().then_some(ino)
}

/// Where an op puts a name: the directory, the name, and whether it makes an empty directory.
type Target<'a> = (Ino, &'a [u8], bool);

/// Where an op puts names, and every entry it changes.
fn names_changed(op: &LogOp) -> (Vec<Target<'_>>, Vec<(Ino, &[u8])>) {
    match op {
        LogOp::Change(Op::Create {
            parent, name, kind, ..
        }) => (
            vec![(*parent, name, *kind == Kind::Dir)],
            vec![(*parent, name.as_slice())],
        ),
        LogOp::Change(Op::Link { parent, name, .. }) => (
            vec![(*parent, name, false)],
            vec![(*parent, name.as_slice())],
        ),
        LogOp::Change(Op::Rename {
            parent,
            name,
            new_parent,
            new_name,
        }) => (
            vec![(*new_parent, new_name, false)],
            vec![
                (*parent, name.as_slice()),
                (*new_parent, new_name.as_slice()),
            ],
        ),
        LogOp::Change(Op::Exchange {
            parent,
            name,
            new_parent,
            new_name,
        }) => (
            vec![(*parent, name, false), (*new_parent, new_name, false)],
            vec![
                (*parent, name.as_slice()),
                (*new_parent, new_name.as_slice()),
            ],
        ),
        LogOp::Change(Op::Unlink { parent, name }) => {
            (Vec::new(), vec![(*parent, name.as_slice())])
        }
        _ => (Vec::new(), Vec::new()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The scan the trie replaces: a key is hidden when it starts with a prefix or is one
    /// without its slash.
    fn scan(exclude: &[String], key: &str) -> bool {
        exclude
            .iter()
            .any(|prefix| key.starts_with(prefix.as_str()) || prefix.strip_suffix('/') == Some(key))
    }

    #[test]
    fn trie_hides_what_the_scan_hides() {
        let exclude: Vec<String> = ["a/", "chat/k1/", "chat/k2/", "x/y/z/", "chat/k10/"]
            .iter()
            .map(|prefix| prefix.to_string())
            .collect();
        let prefixes = Prefixes::new(&exclude, &[]);
        let names = ["a", "b", "chat", "k1", "k10", "k2", "x", "y", "z", "", "k"];
        let mut keys = vec![String::new()];
        for _ in 0..3 {
            let longer: Vec<String> = keys
                .iter()
                .flat_map(|key| {
                    names.iter().map(move |name| match key.is_empty() {
                        true => name.to_string(),
                        false => format!("{key}/{name}"),
                    })
                })
                .collect();
            keys.extend(longer);
        }
        for key in keys {
            assert_eq!(prefixes.hides(&key), scan(&exclude, &key), "{key:?}");
        }
    }

    /// A pattern hides every name that looks like it at its depth, and all below, and nothing else.
    #[test]
    fn a_pattern_hides_by_name() {
        let patterns = ["*/tmp-[0-9a-f]{4}/".to_string()];
        let prefixes = Prefixes::new(&["own/".to_string()], &patterns);
        for hidden in [
            "a/tmp-0a1f",
            "b/tmp-0a1f/x",
            "a/tmp-ffff/b/tmp-0000/y",
            "own/z",
            "own",
        ] {
            assert!(prefixes.hides(hidden), "{hidden}");
        }
        let shown = [
            "a",
            "tmp-0a1f",
            "tmp-0a1f/x",
            "a/tmp-0a1",
            "a/tmp-0a1f0",
            "a/tmp-0A1F",
            "a/b/tmp-0a1f",
            "a/xtmp-0a1f/x",
            "",
        ];
        for shown in shown {
            assert!(!prefixes.hides(shown), "{shown}");
        }
        assert_eq!(prefixes.hidden("a/tmp-ffff/b"), Some(("a/tmp-ffff", true)));
        assert_eq!(prefixes.hidden("own/tmp-ffff/b"), Some(("own", false)));
        assert_eq!(below(&patterns, &["a"]), ["tmp-[0-9a-f]{4}/"]);
        assert_eq!(below(&patterns, &["a", "tmp-ffff", "b"]), ["*/"]);
        assert_eq!(below(&patterns, &["a", "b"]), [""; 0]);
    }

    /// What a pattern may say, and what each says. One that could match nothing, or more than it seems
    /// to, is none.
    #[test]
    fn a_pattern_means_what_it_says() {
        let bad = [
            "",
            "/",
            "a",
            "*//",
            "a/(/",
            "/a/",
            "a|b/",
            "a)|(b/",
            "^a/",
            "a$/",
            "a.+/",
            "a?/",
            "a\\d/",
            "[/",
            "[]/",
            "[^a]/",
            "[z-a]/",
            "[a-]b-]/",
            "a{0}/",
            "a{256}/",
            "a{9999999}/",
            "a{}/",
            "a{2/",
            "{3}/",
            "é{2}/",
            "a{2}{2}/",
            "**/",
            "./",
            "../",
            ".{2}/",
            "a\n/",
        ];
        for bad in bad {
            assert!(!is_pattern(bad), "{bad}");
        }
        let says = [
            ("*", ["", "a", "a\nb"].as_slice(), [].as_slice()),
            ("tmp-*", &["tmp-", "tmp-1"], &["tmp", "xtmp-1"]),
            (
                "a*b*c",
                &["abc", "a--b--c", "abbcc", "abcbc"],
                &["ac", "abcd", "acb", "cba"],
            ),
            ("*aa", &["aa", "aaa", "baa"], &["a", "aab"]),
            ("a*a", &["aa", "aba"], &["a"]),
            ("v1.[0-9]", &["v1.7"], &["v1x7", "v1.77", "v1."]),
            ("[a-c_-]{3}", &["a_c", "---"], &["a_", "a_cc", "a_d"]),
            ("a{3}", &["aaa"], &["aa", "aaaa"]),
            ("é", &["é"], &["e"]),
        ];
        for (name, hides, shows) in says {
            let prefixes = Prefixes::new(&[], &[format!("{name}/")]);
            let hides_it = |shown: &str| prefixes.ends(&prefixes.step(&[0], shown.as_bytes()));
            assert!(hides.iter().all(|shown| hides_it(shown)), "{name}");
            assert!(!shows.iter().any(|shown| hides_it(shown)), "{name}");
        }
        let prefixes = Prefixes::new(&[], &["own-*/".to_string()]);
        assert!(
            prefixes.ends(&prefixes.step(&[0], b"own-\xff\n")),
            "not UTF-8"
        );
    }
}
