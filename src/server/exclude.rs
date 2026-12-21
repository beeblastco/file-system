//! The key prefixes a plain disk keeps out of, as a trie of names, and where the trie's
//! directories sit in the disk's tree. A key, or one op of a commit, is checked in time that
//! grows with its depth, not with how many prefixes there are: a disk may exclude thousands.

use super::table::{LogOp, Refusal, Table};
use crate::proto::{Ino, Kind, Op, ROOT_INO};
use std::collections::BTreeMap;
use std::sync::Arc;

/// The excluded prefixes. Node 0 is the root; `terminal` marks a prefix's own directory.
#[derive(Debug, Default)]
pub struct Prefixes {
    nodes: Vec<Node>,
}

/// Where the directories of `prefixes` are in one table: `at` by inode, `ino_of` by node.
/// The maps are persistent, so a commit's trial copy is cheap.
#[derive(Clone, Debug)]
pub struct Placed {
    prefixes: Arc<Prefixes>,
    at: imbl::HashMap<Ino, usize>,
    ino_of: imbl::HashMap<usize, Ino>,
}

#[derive(Debug, Default)]
struct Node {
    children: BTreeMap<Vec<u8>, usize>,
    terminal: bool,
}

impl Prefixes {
    /// The trie of `exclude`, each entry a key prefix such as `a/` or `chat/k1/`.
    pub fn new(exclude: &[String]) -> Prefixes {
        let mut prefixes = Prefixes {
            nodes: vec![Node::default()],
        };
        for entry in exclude {
            let mut node = 0;
            for name in entry.trim_end_matches('/').split('/') {
                node = match prefixes.nodes[node].children.get(name.as_bytes()) {
                    Some(child) => *child,
                    None => {
                        prefixes.nodes.push(Node::default());
                        let child = prefixes.nodes.len() - 1;
                        prefixes.nodes[node]
                            .children
                            .insert(name.as_bytes().to_vec(), child);
                        child
                    }
                };
            }
            prefixes.nodes[node].terminal = true;
        }

        prefixes
    }

    /// True when `key` is a prefix's own directory key or lies below one.
    pub fn hides(&self, key: &str) -> bool {
        let mut node = 0;
        for name in key.split('/') {
            if self.nodes[node].terminal {
                return true;
            }
            match self.nodes[node].children.get(name.as_bytes()) {
                Some(child) => node = *child,
                None => return false,
            }
        }

        self.nodes[node].terminal
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.len() == 1
    }
}

impl Placed {
    /// Finds the prefixes' directories in `table`.
    pub fn new(prefixes: Arc<Prefixes>, table: &Table) -> Placed {
        let mut placed = Placed {
            prefixes: prefixes,
            at: imbl::HashMap::new(),
            ino_of: imbl::HashMap::new(),
        };
        placed.bind(0, ROOT_INO, table, &mut Vec::new());

        placed
    }

    /// Refuses `op` on `table` when it makes a name at or below an excluded prefix; an empty
    /// directory at a prefix itself may be made, as a mount point.
    pub fn check(&self, table: &Table, op: &LogOp) -> Result<(), Refusal> {
        for (parent, name, empty_dir) in names_changed(op).0 {
            let mut at = Some(parent);
            while let Some(dir) = at {
                if self
                    .node_at(dir)
                    .is_some_and(|node| self.prefixes.nodes[node].terminal)
                {
                    return Err(refused());
                }
                at = table.parent(dir);
            }
            let child = self
                .node_at(parent)
                .and_then(|node| self.prefixes.nodes[node].children.get(name).copied());
            if child.is_some_and(|child| self.prefixes.nodes[child].terminal) && !empty_dir {
                return Err(refused());
            }
        }

        Ok(())
    }

    /// Moves the placement along with `op`, `after` being the table the op left. Refuses an op
    /// that put a directory with entries, or anything but a directory, in a prefix's place, as a
    /// rename of a directory above it can.
    pub fn follow(&mut self, op: &LogOp, after: &Table) -> Result<(), Refusal> {
        for (dir, name) in names_changed(op).1 {
            let Some(child) = self
                .node_at(dir)
                .and_then(|node| self.prefixes.nodes[node].children.get(name).copied())
            else {
                continue;
            };
            let mut old = Vec::new();
            self.unbind(child, &mut old);
            let mut new = Vec::new();
            if let Some(ino) = dir_entry(after, dir, name) {
                self.bind(child, ino, after, &mut new);
            }
            let filled = new.iter().any(|(node, ino)| {
                self.prefixes.nodes[*node].terminal
                    && !old.contains(&(*node, *ino))
                    && after.dir(*ino).is_ok_and(|entries| !entries.is_empty())
            });
            let blocked = new.iter().any(|(node, ino)| {
                let children = &self.prefixes.nodes[*node].children;
                !old.contains(&(*node, *ino))
                    && children.iter().any(|(name, child)| {
                        self.prefixes.nodes[*child].terminal
                            && after
                                .dir(*ino)
                                .is_ok_and(|entries| entries.contains_key(name))
                            && dir_entry(after, *ino, name).is_none()
                    })
            });
            if filled || blocked {
                return Err(refused());
            }
        }

        Ok(())
    }

    /// True while this placement was made for `prefixes`.
    pub fn is_for(&self, prefixes: &Arc<Prefixes>) -> bool {
        Arc::ptr_eq(&self.prefixes, prefixes)
    }

    /// Places `node` at directory `ino` and its children below it, noting each binding.
    fn bind(&mut self, node: usize, ino: Ino, table: &Table, bound: &mut Vec<(usize, Ino)>) {
        self.at.insert(ino, node);
        self.ino_of.insert(node, ino);
        bound.push((node, ino));
        let prefixes = self.prefixes.clone();
        for (name, child) in &prefixes.nodes[node].children {
            if let Some(below) = dir_entry(table, ino, name) {
                self.bind(*child, below, table, bound);
            }
        }
    }

    fn node_at(&self, ino: Ino) -> Option<usize> {
        self.at.get(&ino).copied()
    }

    /// Takes `node` and everything below it out of the placement, noting each binding.
    fn unbind(&mut self, node: usize, unbound: &mut Vec<(usize, Ino)>) {
        let Some(ino) = self.ino_of.remove(&node) else {
            return;
        };
        if self.at.get(&ino) == Some(&node) {
            self.at.remove(&ino);
        }
        unbound.push((node, ino));
        let prefixes = self.prefixes.clone();
        for child in prefixes.nodes[node].children.values() {
            self.unbind(*child, unbound);
        }
    }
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
        let prefixes = Prefixes::new(&exclude);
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
}
