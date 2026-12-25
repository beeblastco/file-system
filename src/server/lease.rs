//! Who may write to a disk. A lone writer holds the whole disk and works ahead of the server.
//! When anyone else wants to write, that hold is recalled and every writer works in shared
//! mode. The last writer left gets the whole disk back after a quiet while.
//!
//! In shared mode a writer that makes a directory gets a delegation on it: it changes the
//! namespace inside alone and ships later, as the holder of the whole lease does. Whoever else
//! changes a name inside first recalls it. Delegations never overlap between writers.
//!
//! A mount that asks for the disk exclusively holds the whole lease and is never recalled:
//! other writable mounts join read-only and API writes are refused until it leaves or has been
//! gone for the grace.

use super::table::{LogOp, Table};
use crate::proto::{HOLD, Ino, Kind, Lease, Op, ROOT_INO, WriteMode};
use std::collections::{HashMap, HashSet, VecDeque};
use std::time::{Duration, Instant};

/// Files replaced on a condition whose late writers are told, at most; the oldest go first.
const EDITS_KEPT: usize = 4096;
/// How long a writer that went silent keeps its place: a dropped connection may come back, and
/// a recalled holder may still be flushing.
pub const GRACE: Duration = Duration::from_secs(5);
/// How long a writer must have been the only one before it gets the whole lease back.
pub const REGRANT_AFTER: Duration = Duration::from_secs(10);
/// How long it waits for one that lost its place in silence: that one may come back with changes,
/// and gets its delegations back only while nobody holds the whole lease.
pub const AWAY_LIMIT: Duration = Duration::from_secs(120);
/// How long after a recall a holder that keeps shipping may keep the whole lease, at most.
/// Below the 45 s a new writer waits in `Disk::join`, so the newcomer gets in.
pub const SHIP_LIMIT: Duration = Duration::from_secs(40);

/// How long a writer may owe a flush it was asked for without shipping anything, though it is
/// connected and heard from. Then it loses its place, as a silent one does: what it still holds is
/// refused and it is told. It bounds how long one stuck mount refuses every edit and checkpoint.
pub const OWED_LIMIT: Duration = Duration::from_secs(120);

/// What a commit of a shared writer hands out, from `LeaseTable::grants`. `made` holds the
/// positions, among its `Create` ops with `ino` 0, of the directories it now changes alone.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Grants {
    pub held: Vec<Ino>,
    pub made: Vec<usize>,
    pub reserve: bool,
}

/// What a writable mount that reconnects held: it gets that back or nothing.
#[derive(Clone, Copy, Debug)]
pub enum Resume<'a> {
    Nothing,
    Whole,
    Delegations(&'a [Ino]),
}

/// What `join` and `recall` say to someone who wants to write.
#[derive(Debug, PartialEq, Eq)]
pub enum Join {
    Lease(Lease),
    /// An exclusive join while another mount writes or holds the disk exclusively.
    Busy,
    /// The mount has said `Hello` on a later connection already: this one is dead.
    Late,
    /// The holder of the whole lease was told to share. Ask again when the lease table changes,
    /// and at the latest at this time, when a silent holder has lost its place.
    Wait(Instant),
}

/// How far the other writers are with a flush that `hold` or `settle` waits for.
#[derive(Debug, PartialEq, Eq)]
pub enum Settling {
    /// Each committed what it held, or there is none.
    Done,
    /// One has not yet. With `asked` it was asked only now, so the watchers must be woken.
    Waiting { flush: u64, asked: bool },
    /// One that has not is connected and was silent for the grace.
    Silent,
}

/// A file that a conditional edit of `holder` (None for the API) is about to change. Until
/// `until` every other writer that answered flush `flush` answers no write to it, so what it
/// wrote is committed and it writes nothing unseen before the edit's commit.
#[derive(Debug)]
struct Hold {
    flush: u64,
    holder: Option<String>,
    ino: Ino,
    until: Instant,
}

/// The writers of one disk. `flushes` counts the flushes asked for, by snapshots and edits.
/// `delegations` holds, by directory, the subtrees that one shared writer changes alone.
#[derive(Debug, Default)]
pub struct LeaseTable {
    /// The writers that lost their place in silence less than `AWAY_LIMIT` ago, and when.
    away: HashMap<String, Instant>,
    delegations: HashMap<Ino, Delegation>,
    /// The holder of the whole lease when it holds the disk exclusively.
    /// The files edited on a condition, oldest first, each with the writers that had settled.
    /// Data that any other one kept back for such a file was written before the edit.
    edits: VecDeque<(Ino, HashSet<String>)>,
    exclusive: Option<String>,
    flushes: u64,
    /// Set when no writer may work ahead of the server: there is no whole lease and no
    /// delegation, so every namespace change reaches the server before it is answered.
    guarded: bool,
    /// Files that a rule hid (`note_hidden`).
    hidden: HashSet<Ino>,
    holds: Vec<Hold>,
    /// When a second writer or an API write was last seen.
    other_at: Option<Instant>,
    /// True while someone waits for the holder of the whole lease to share it.
    recalled: bool,
    /// When the recalled holder loses the whole lease, alive or not: `GRACE` after the recall,
    /// pushed back by each commit it ships, never past `SHIP_LIMIT` after the recall.
    recall_deadline: Option<(Instant, Instant)>,
    /// Where the disk stood when this server opened it, 0 without a rule: what one hid before that is
    /// not in `hidden`.
    unsure_until: u64,
    whole: Option<String>,
    writers: HashMap<String, Writer>,
}

/// One directory subtree that `holder` changes alone. `recalled` while someone waits for it.
#[derive(Debug)]
struct Delegation {
    holder: String,
    recalled: bool,
}

/// One writable mount. `connection` tells a reconnect apart from the connection it replaced.
/// `seen` is when it last sent anything, or when its connection dropped. `asked` is the
/// latest flush asked of it and `flushed` the latest it answered; both survive a reconnect.
/// `pooled` while inode numbers it has not run out of are set aside for it. `held` are the files
/// of other writers' holds that its last pull was told. `owes_since` is when it was asked for the
/// flush it owes, or last shipped something since; it survives a reconnect too.
#[derive(Debug)]
struct Writer {
    asked: u64,
    connected: bool,
    connection: u64,
    flushed: u64,
    held: Vec<Ino>,
    owes_since: Option<Instant>,
    pooled: bool,
    seen: Instant,
}

impl Writer {
    /// Asks for flush `flush`. The time it may take counts from the first one it still owes.
    fn ask(&mut self, flush: u64, now: Instant) {
        self.asked = self.asked.max(flush);
        if self.asked > self.flushed {
            self.owes_since.get_or_insert(now);
        }
    }
}

impl LeaseTable {
    /// Asks every writer to commit what it holds. Returns the number of the flush, for
    /// `unflushed`.
    pub fn ask_flush(&mut self, now: Instant) -> u64 {
        self.flushes += 1;
        for writer in self.writers.values_mut() {
            writer.ask(self.flushes, now);
        }

        self.flushes
    }

    /// True while any writer is connected or within its grace.
    pub fn busy(&mut self, now: Instant) -> bool {
        self.expire(now);

        !self.writers.is_empty()
    }

    /// Recalls the delegations held by others than `client` (None for the API) that `ops`
    /// would change a name inside: any at or above a directory an op changes an entry of, and
    /// any at or below a directory that an op moves, removes or replaces. A holder silent for
    /// the grace loses its place here. True while one of them is still held: the caller asks
    /// again later.
    pub fn conflicts(
        &mut self,
        client: Option<&str>,
        ops: &[LogOp],
        table: &Table,
        now: Instant,
    ) -> bool {
        let foreign = |delegation: &Delegation| Some(delegation.holder.as_str()) != client;
        if !self.delegations.values().any(foreign) {
            return false;
        }
        let dir_at = |parent: &Ino, name: &Vec<u8>| {
            let entry = table
                .dir(*parent)
                .ok()
                .and_then(|entries| entries.get(name));
            entry.copied().filter(|ino| table.parent(*ino).is_some())
        };
        let mut wanted = HashSet::new();
        let mut walked = HashSet::new();
        for op in ops {
            let (dirs, subtrees) = match op {
                LogOp::Change(Op::Create { parent, .. } | Op::Link { parent, .. }) => {
                    ([Some(*parent), None], [None, None])
                }
                LogOp::Change(Op::Unlink { parent, name }) => {
                    ([Some(*parent), None], [dir_at(parent, name), None])
                }
                LogOp::Change(
                    Op::Rename {
                        parent,
                        name,
                        new_parent,
                        new_name,
                    }
                    | Op::Exchange {
                        parent,
                        name,
                        new_parent,
                        new_name,
                    },
                ) => (
                    [Some(*parent), Some(*new_parent)],
                    [dir_at(parent, name), dir_at(new_parent, new_name)],
                ),
                _ => continue,
            };
            for dir in dirs.into_iter().flatten() {
                let mut at = Some(dir);
                while let Some(current) = at.filter(|current| walked.insert(*current)) {
                    if self.delegations.get(&current).is_some_and(foreign) {
                        wanted.insert(current);
                    }
                    at = table.parent(current);
                }
            }
            for subtree in subtrees.into_iter().flatten() {
                let inside = self.delegations.iter().filter(|(dir, delegation)| {
                    foreign(delegation) && table.is_inside(**dir, subtree)
                });
                wanted.extend(inside.map(|(dir, _)| *dir));
            }
        }

        self.recall_delegations(wanted, now)
    }

    /// True when another holder's delegation sits at, above or below one of `dirs`, so `client`
    /// cannot have them back without nesting delegations.
    pub fn nests(&self, client: &str, dirs: &[Ino], table: &Table) -> bool {
        let others = self.delegations.iter().filter(|(_, d)| d.holder != client);

        others.into_iter().any(|(held, _)| {
            dirs.iter()
                .any(|dir| table.is_inside(*dir, *held) || table.is_inside(*held, *dir))
        })
    }

    /// Recalls every delegation, for a change of the whole tree. True while one is still held.
    pub fn conflicts_all(&mut self, now: Instant) -> bool {
        let every = self.delegations.keys().copied().collect();

        self.recall_delegations(every, now)
    }

    /// How many delegations are held.
    pub fn delegations(&self) -> usize {
        self.delegations.len()
    }

    /// The client that holds the delegation on `dir`.
    pub fn delegation_holder(&self, dir: Ino) -> Option<&str> {
        self.delegations
            .get(&dir)
            .map(|delegation| delegation.holder.as_str())
    }

    /// Every delegation as `(directory, holder, recalled)`, by directory.
    pub fn delegation_list(&self) -> Vec<(Ino, String, bool)> {
        let mut list: Vec<(Ino, String, bool)> = self
            .delegations
            .iter()
            .map(|(dir, delegation)| (*dir, delegation.holder.clone(), delegation.recalled))
            .collect();
        list.sort();

        list
    }

    /// Takes away everything `client` holds, at an operator's word: its place as a writer, the
    /// whole lease and its delegations, as if it had been silent for the grace. Its next commit
    /// is refused and its next pull says read-only. False when it holds nothing.
    pub fn evict(&mut self, client: &str, now: Instant) -> bool {
        if !self.writers.contains_key(client) {
            return false;
        }
        self.remove(client, now);

        true
    }

    /// What a commit of `client` hands out when it is a shared writer: the directories that
    /// its `Create` ops with `ino` 0 make outside its own delegations, which it will change
    /// alone, and inode numbers when it needs them. It needs them for its first delegation, and
    /// when it made an inode inside one with the server's number, because it ran out or does
    /// not know the delegation: those are told again. None for anyone else.
    pub fn grants(&self, client: &str, ops: &[LogOp], table: &Table) -> Option<Grants> {
        let writer = self.writers.get(client)?;
        if self.whole.as_deref() == Some(client) {
            return None;
        }
        if self.guarded {
            return Some(Grants::default());
        }
        let mut grants = Grants::default();
        let numbered = ops.iter().filter_map(|op| match op {
            LogOp::Change(Op::Create {
                parent,
                ino: 0,
                kind,
                ..
            }) => Some((*parent, *kind)),
            _ => None,
        });
        for (index, (parent, kind)) in numbered.enumerate() {
            match self.owner(client, parent, table) {
                Some(dir) => grants.held.push(dir),
                None if kind == Kind::Dir => grants.made.push(index),
                None => {}
            }
        }
        grants.held.dedup();
        grants.reserve = !grants.held.is_empty() || (!grants.made.is_empty() && !writer.pooled);

        Some(grants)
    }

    /// Hands `client` the subtrees under `dirs`.
    pub fn grant(&mut self, client: &str, dirs: &[Ino]) {
        for dir in dirs {
            let delegation = Delegation {
                holder: client.to_string(),
                recalled: false,
            };
            self.delegations.insert(*dir, delegation);
        }
    }

    /// Admits a writable mount. A newcomer gets the whole lease on a disk nobody writes, waits
    /// while another client holds it, and gets a shared lease otherwise. A client that
    /// reconnects gets back what it held or nothing: the whole lease when nobody else writes
    /// and the disk is not `stale` for it, and its delegations when the server still knows it
    /// as their holder or, after losing its place, when the disk is not `stale` for it.
    /// While another mount holds the disk exclusively, an `Auto` mount joins read-only. An
    /// `Exclusive` mount gets the whole lease only when no other mount writes; `Force` takes
    /// everything every other writer holds first.
    pub fn join(
        &mut self,
        client_id: &str,
        connection: u64,
        resume: Resume,
        stale: bool,
        mode: WriteMode,
        now: Instant,
    ) -> Join {
        self.expire(now);
        // Greetings are worked on side by side: one whose connection broke may come last.
        let latest = self.writers.get(client_id).map(|writer| writer.connection);
        if latest.is_some_and(|latest| latest > connection) {
            return Join::Late;
        }
        self.away.remove(client_id);
        let exclusive_other = self
            .exclusive
            .as_deref()
            .is_some_and(|holder| holder != client_id);
        let others: Vec<String> = self
            .writers
            .keys()
            .filter(|id| *id != client_id)
            .cloned()
            .collect();
        match mode {
            WriteMode::Auto | WriteMode::ReadOnly if exclusive_other => {
                return Join::Lease(Lease::ReadOnly);
            }
            WriteMode::Exclusive
                if exclusive_other || (!others.is_empty() && matches!(resume, Resume::Nothing)) =>
            {
                return Join::Busy;
            }
            WriteMode::Force => {
                for other in &others {
                    self.remove(other, now);
                }
            }
            _ => {}
        }
        let held_by_other = self
            .whole
            .as_deref()
            .is_some_and(|holder| holder != client_id);
        let others = |writers: &HashMap<String, Writer>| writers.keys().any(|id| id != client_id);
        let known = self.writers.contains_key(client_id);
        let kept = match resume {
            Resume::Nothing => true,
            Resume::Delegations(_) if self.guarded => false,
            Resume::Whole => {
                !stale && !held_by_other && (self.whole.is_some() || !others(&self.writers))
            }
            Resume::Delegations(dirs) if known => dirs.iter().all(|dir| {
                let delegation = self.delegations.get(dir);
                delegation.is_some_and(|delegation| delegation.holder == client_id)
            }),
            Resume::Delegations(dirs) => {
                let free = dirs.iter().all(|dir| !self.delegations.contains_key(dir));
                !stale && !held_by_other && free
            }
        };
        if !kept {
            self.remove(client_id, now);
            return Join::Lease(Lease::ReadOnly);
        }
        if held_by_other && let Some(until) = self.recall(now) {
            return Join::Wait(until);
        }
        let others = others(&self.writers);
        let before = self.writers.get(client_id);
        let writer = Writer {
            asked: before.map_or(0, |writer| writer.asked),
            connected: true,
            connection: connection,
            flushed: before.map_or(0, |writer| writer.flushed),
            held: Vec::new(),
            owes_since: before.and_then(|writer| writer.owes_since),
            pooled: before.is_some_and(|writer| writer.pooled),
            seen: now,
        };
        self.writers.insert(client_id.to_string(), writer);
        if let Resume::Delegations(dirs) = resume {
            self.grant(client_id, dirs);
            self.other_at = Some(now);
            return Join::Lease(Lease::Shared);
        }
        if others || self.guarded {
            self.other_at = Some(now);
            return Join::Lease(Lease::Shared);
        }
        self.whole = Some(client_id.to_string());
        if matches!(mode, WriteMode::Exclusive | WriteMode::Force) {
            self.exclusive = Some(client_id.to_string());
        }

        Join::Lease(Lease::Whole)
    }

    /// The client that holds the disk exclusively.
    pub fn exclusive(&self) -> Option<&str> {
        self.exclusive.as_deref()
    }

    /// Holds file `ino` for a conditional edit of `holder`, None for the API: every other writer
    /// is asked to commit what it holds and to answer no write to the file from then on. Ask
    /// again until it is `Done`, then commit while `settled`, then `unhold`. A hold that ran out
    /// starts over, with less to commit. Unlike `unflushed` it takes no silent writer's place:
    /// an edit is not worth what that one still holds. One that owes a flush for `OWED_LIMIT` loses
    /// it all the same (`expire`).
    pub fn hold(&mut self, ino: Ino, holder: Option<&str>, now: Instant) -> Settling {
        self.expire(now);
        if self.others(holder).next().is_none() {
            self.note_edit(ino, HashSet::new());
            return Settling::Done;
        }
        let flush = self.held_since(ino, holder, now);
        let settling = self.settle(flush, holder, now);
        if settling == Settling::Done {
            let settled = self.others(holder).map(|(client, _)| client.clone());
            let settled = settled.collect();
            self.note_edit(ino, settled);
        }

        settling
    }

    /// Holds every file, as `hold` does one, for a rule that hides some of them. True once each writer
    /// has committed what it held. One that is silent is not waited for: what it still holds for a
    /// file that was hidden is named to it as lost (`note_hidden`).
    pub fn hold_all(&mut self, now: Instant) -> bool {
        self.expire(now);
        let flush = self.held_since(ROOT_INO, None, now);
        for writer in self.writers.values_mut() {
            if writer.flushed < flush && now < writer.seen + GRACE {
                writer.ask(flush, now);
            }
        }

        self.holds_all(now)
    }

    /// True while `hold_all` is in force and every writer that is not silent has answered it.
    pub fn holds_all(&self, now: Instant) -> bool {
        let mut holds = self.holds.iter();
        let hold = holds.find(|hold| hold.ino == ROOT_INO && now < hold.until);

        self.whole.is_none()
            && hold.is_some_and(|hold| {
                let mut writers = self.writers.values();

                writers.all(|writer| writer.flushed >= hold.flush || now >= writer.seen + GRACE)
            })
    }

    /// Notes files that a rule is about to hide, or with `hidden` false that it did not: whatever is
    /// written to a hidden file is lost.
    pub fn note_hidden(&mut self, files: &HashSet<Ino>, hidden: bool) {
        match hidden {
            true => self.hidden.extend(files),
            false => self.hidden.retain(|ino| !files.contains(ino)),
        }
    }

    pub fn is_hidden(&self, ino: Ino) -> bool {
        self.hidden.contains(&ino)
    }

    /// The flush that came with the hold of `holder` on `ino`, which is made when it is not there.
    fn held_since(&mut self, ino: Ino, holder: Option<&str>, now: Instant) -> u64 {
        self.holds.retain(|hold| now < hold.until);
        let mine = |hold: &&Hold| hold.ino == ino && hold.holder.as_deref() == holder;
        if let Some(hold) = self.holds.iter().find(mine) {
            return hold.flush;
        }
        self.flushes += 1;
        self.holds.push(Hold {
            flush: self.flushes,
            holder: holder.map(str::to_string),
            ino: ino,
            until: now + HOLD,
        });

        self.flushes
    }

    /// Asks every writer but `asker` to commit what it holds, with `flush` 0, or says how far
    /// they are with the `flush` a call before answered.
    pub fn settle_others(&mut self, flush: u64, asker: &str, now: Instant) -> Settling {
        self.expire(now);
        if self.others(Some(asker)).next().is_none() {
            return Settling::Done;
        }
        let known = flush > 0 && flush <= self.flushes;
        if !known {
            self.flushes += 1;
        }
        let flush = if known { flush } else { self.flushes };

        self.settle(flush, Some(asker), now)
    }

    /// True while a commit of `holder` may change file `ino` on the condition it checked: every
    /// other writer has committed what it held and holds back its writes to the file.
    pub fn settled(&self, ino: Ino, holder: Option<&str>, now: Instant) -> bool {
        let hold = self
            .holds
            .iter()
            .find(|hold| hold.ino == ino && hold.holder.as_deref() == holder && now < hold.until);

        self.others(holder)
            .all(|(_, writer)| hold.is_some_and(|hold| writer.flushed >= hold.flush))
    }

    /// Ends a hold, after the commit it was for or without one. A file that is not `gone` loses
    /// no data of a writer that was away.
    pub fn unhold(&mut self, ino: Ino, holder: Option<&str>, gone: bool) {
        self.holds
            .retain(|hold| hold.ino != ino || hold.holder.as_deref() != holder);
        if !gone {
            self.edits.retain(|(edit, _)| *edit != ino);
        }
    }

    /// The files other writers hold, for the `Pulled` of a writer.
    pub fn held(&mut self, client_id: &str, connection: u64, now: Instant) -> Vec<Ino> {
        self.holds.retain(|hold| now < hold.until);
        let foreign = self.holds.iter();
        let foreign = foreign.filter(|hold| hold.holder.as_deref() != Some(client_id));
        let held: Vec<Ino> = foreign.map(|hold| hold.ino).collect();
        let writer = self.writers.get_mut(client_id);
        let Some(writer) = writer.filter(|writer| writer.connection == connection) else {
            return Vec::new();
        };
        writer.held = held.clone();

        held
    }

    /// True for a file, gone since, that was hidden or edited on a condition while `client` was away:
    /// what it kept back for the file was written before that and seen by nobody. `seen` is where
    /// the disk stood when the client last looked. From before this server started nobody knows whether
    /// a rule hid the file or a mount deleted it: it counts as hidden.
    pub fn edited_without(&self, ino: Ino, client: &str, seen: u64) -> bool {
        seen < self.unsure_until
            || self.hidden.contains(&ino)
            || self
                .edits
                .iter()
                .any(|(edit, settled)| *edit == ino && !settled.contains(client))
    }

    /// The flush this connection still owes, for its `Pulled`.
    pub fn flush_due(&self, client_id: &str, connection: u64) -> Option<u64> {
        let writer = self.writers.get(client_id)?;
        let due = writer.connection == connection && writer.asked > writer.flushed;

        due.then_some(writer.asked)
    }

    /// Notes that this connection committed everything it held when flush `flush` was asked.
    pub fn flushed(&mut self, client_id: &str, connection: u64, flush: u64, now: Instant) {
        if let Some(writer) = self
            .writers
            .get_mut(client_id)
            .filter(|writer| writer.connection == connection)
        {
            let flush = flush.min(writer.asked);
            if flush > writer.flushed {
                writer.flushed = flush;
                writer.owes_since = (flush < writer.asked).then_some(now);
            }
        }
    }

    /// Ends the place of a connection that goes away: at once after a clean goodbye, after the
    /// grace otherwise, so a reconnect can resume.
    pub fn leave(&mut self, client_id: &str, connection: u64, clean: bool, now: Instant) {
        let Some(writer) = self
            .writers
            .get_mut(client_id)
            .filter(|writer| writer.connection == connection)
        else {
            return;
        };
        if clean {
            self.remove(client_id, now);
        } else {
            writer.connected = false;
            writer.seen = now;
        }
    }

    /// The delegation of `client` that `dir` sits inside, if any.
    pub fn owner(&self, client: &str, dir: Ino, table: &Table) -> Option<Ino> {
        let mut at = Some(dir);
        while let Some(current) = at {
            let delegation = self.delegations.get(&current);
            if delegation.is_some_and(|delegation| delegation.holder == client) {
                return Some(current);
            }
            at = table.parent(current);
        }

        None
    }

    /// Notes that inode numbers are set aside for `client`.
    pub fn pooled(&mut self, client: &str) {
        if let Some(writer) = self.writers.get_mut(client) {
            writer.pooled = true;
        }
    }

    /// The lease of a connection right now and whether its whole lease is recalled. Called for
    /// every `Pull`, so it also counts as a sign of life, and it is where the last writer left
    /// gets the whole lease back.
    pub fn poll(&mut self, client_id: &str, connection: u64, now: Instant) -> (Lease, bool) {
        self.expire(now);
        if !self.writes(client_id, connection) {
            return (Lease::ReadOnly, false);
        }
        self.touch(client_id, connection, now);
        if self.whole.as_deref() == Some(client_id) {
            return (Lease::Whole, self.recalled);
        }
        let quiet = self
            .other_at
            .is_none_or(|at| now.saturating_duration_since(at) >= REGRANT_AFTER);
        let alone = self.writers.len() == 1 && self.away.is_empty();
        if self.whole.is_none() && alone && quiet && !self.guarded {
            self.whole = Some(client_id.to_string());
            self.delegations.clear();
            return (Lease::Whole, false);
        }

        (Lease::Shared, false)
    }

    /// Asks the holder of the whole lease to share it, for someone else who wants to write.
    /// None when nobody holds it (any more): the caller may write. A holder that has been
    /// silent for the grace, or has not given the lease up by the recall's deadline, loses its
    /// place here. A holder of the disk exclusively is never asked: the caller checks
    /// `exclusive` first.
    pub fn recall(&mut self, now: Instant) -> Option<Instant> {
        self.expire(now);
        let silent_at = self
            .whole
            .as_ref()
            .and_then(|holder| self.writers.get(holder))
            .map(|writer| writer.seen + GRACE);
        if silent_at.is_some() && self.recall_deadline.is_none() {
            self.recall_deadline = Some((now, now + GRACE));
        }
        let silent_at = silent_at.map(|silent_at| {
            self.recall_deadline
                .map_or(silent_at, |(_, deadline)| silent_at.min(deadline))
        });
        match silent_at {
            Some(silent_at) if now < silent_at => {
                self.recalled = true;
                Some(silent_at)
            }
            Some(_) => {
                let holder = self.whole.clone().unwrap_or_default();
                self.lose(&holder, now);
                self.other_at = Some(now);
                None
            }
            None => {
                self.other_at = Some(now);
                None
            }
        }
    }

    /// The delegations of `client` that someone waits for.
    pub fn recalled(&self, client: &str) -> Vec<Ino> {
        let recalled = self
            .delegations
            .iter()
            .filter(|(_, delegation)| delegation.recalled && delegation.holder == client);

        recalled.map(|(dir, _)| *dir).collect()
    }

    /// `client` gives up its delegations on `dirs`, after it committed what it made inside.
    pub fn release(&mut self, client: &str, connection: u64, dirs: &[Ino]) {
        if !self.writes(client, connection) {
            return;
        }
        for dir in dirs {
            if self
                .delegations
                .get(dir)
                .is_some_and(|delegation| delegation.holder == client)
            {
                self.delegations.remove(dir);
            }
        }
    }

    /// None once every writer asked for flush `flush` has answered it or is gone. A writer
    /// that has been silent for the grace loses its place here, as a silent holder does when
    /// recalled. Otherwise when the first one that has not answered will have been silent
    /// that long.
    pub fn unflushed(&mut self, flush: u64, now: Instant) -> Option<Instant> {
        self.expire(now);
        let owing: Vec<(String, Instant)> = self
            .writers
            .iter()
            .filter(|(_, writer)| writer.asked >= flush && writer.flushed < flush)
            .map(|(client_id, writer)| (client_id.clone(), writer.seen + GRACE))
            .collect();
        let mut waiting: Option<Instant> = None;
        for (client_id, silent_at) in owing {
            if now >= silent_at {
                self.lose(&client_id, now);
            } else {
                waiting = Some(waiting.map_or(silent_at, |first| first.min(silent_at)));
            }
        }

        waiting
    }

    /// Keeps every writer from working ahead of the server from now on, or lets them again.
    /// The caller recalls what is held already.
    pub fn set_unsure_until(&mut self, seq: u64) {
        self.unsure_until = seq;
    }

    pub fn set_guarded(&mut self, guarded: bool) {
        self.guarded = guarded;
    }

    /// The holder gives up the whole lease and stays as a shared writer.
    pub fn share(&mut self, client_id: &str, connection: u64, now: Instant) {
        if self.whole.as_deref() == Some(client_id) && self.writes(client_id, connection) {
            self.whole = None;
            self.recalled = false;
            self.recall_deadline = None;
            self.other_at = Some(now);
        }
    }

    /// Notes that `client` committed or is sending a commit: one that owes a flush gets
    /// `OWED_LIMIT` more, and a recalled holder that is shipping what it kept back `GRACE` more, up
    /// to `SHIP_LIMIT` after the recall.
    pub fn shipped(&mut self, client: &str, now: Instant) {
        if let Some(writer) = self.writers.get_mut(client) {
            writer.owes_since = writer.owes_since.map(|_| now);
        }
        if self.whole.as_deref() != Some(client) {
            return;
        }
        if let Some((recalled_at, deadline)) = self.recall_deadline {
            let later = (now + GRACE).min(recalled_at + SHIP_LIMIT);
            self.recall_deadline = Some((recalled_at, deadline.max(later)));
        }
    }

    /// Notes that the server keeps a commit of `client` waiting for memory. That is no time the
    /// client took: a flush it owes and a recall of its whole lease count from now on.
    pub fn stalled(&mut self, client: &str, now: Instant) {
        self.shipped(client, now);
        if self.whole.as_deref() == Some(client) && self.recall_deadline.is_some() {
            self.recall_deadline = Some((now, now + GRACE));
        }
    }

    /// Takes out writers gone for the grace or owing a flush for too long, and a recalled holder
    /// past its deadline. The commit path calls it, so their commits are refused at once.
    pub fn tick(&mut self, now: Instant) {
        self.expire(now);
    }

    /// Notes that a writer sent something, so it is not taken for dead.
    pub fn touch(&mut self, client_id: &str, connection: u64, now: Instant) {
        if let Some(writer) = self
            .writers
            .get_mut(client_id)
            .filter(|writer| writer.connection == connection)
        {
            writer.seen = now;
        }
    }

    /// True while the server waits for this client: its whole lease or a delegation is
    /// recalled, it owes a flush, or it still holds back writes to a file nobody holds any more.
    pub fn wanted(&self, client_id: &str) -> bool {
        let recalled = self.recalled && self.whole.as_deref() == Some(client_id);
        let delegation = self
            .delegations
            .values()
            .any(|delegation| delegation.recalled && delegation.holder == client_id);
        let foreign = |ino: &Ino| {
            self.holds
                .iter()
                .any(|hold| hold.ino == *ino && hold.holder.as_deref() != Some(client_id))
        };
        let owes = self.writers.get(client_id).is_some_and(|writer| {
            writer.asked > writer.flushed || !writer.held.iter().all(foreign)
        });

        recalled || delegation || owes
    }

    /// The client that holds the whole lease.
    pub fn whole(&self) -> Option<&str> {
        self.whole.as_deref()
    }

    /// True while `client` is a writer, connected or within its grace.
    pub fn knows(&self, client: &str) -> bool {
        self.writers.contains_key(client)
    }

    /// How many writable mounts the disk has.
    pub fn writers(&self) -> usize {
        self.writers.len()
    }

    /// Every writer as `(client, connected)`, by client.
    pub fn writer_list(&self) -> Vec<(String, bool)> {
        let mut list: Vec<(String, bool)> = self
            .writers
            .iter()
            .map(|(client, writer)| (client.clone(), writer.connected))
            .collect();
        list.sort();

        list
    }

    /// True when this connection may commit.
    pub fn writes(&self, client_id: &str, connection: u64) -> bool {
        self.writers
            .get(client_id)
            .is_some_and(|writer| writer.connected && writer.connection == connection)
    }

    /// Keeps which writers had settled for an edit of `ino`.
    fn note_edit(&mut self, ino: Ino, settled: HashSet<String>) {
        self.edits.retain(|(edit, _)| *edit != ino);
        self.edits.push_back((ino, settled));
        if self.edits.len() > EDITS_KEPT {
            self.edits.pop_front();
        }
    }

    /// Every writer but `client`.
    fn others(&self, client: Option<&str>) -> impl Iterator<Item = (&String, &Writer)> {
        let writers = self.writers.iter();

        writers.filter(move |(id, _)| Some(id.as_str()) != client)
    }

    /// Asks every writer but `asker` for `flush` that was not asked yet, and says how far they
    /// are.
    fn settle(&mut self, flush: u64, asker: Option<&str>, now: Instant) -> Settling {
        let mut asked = false;
        let mut settling = Settling::Done;
        for (client, writer) in self.writers.iter_mut() {
            if Some(client.as_str()) == asker || writer.flushed >= flush {
                continue;
            }
            if writer.connected && now >= writer.seen + GRACE {
                return Settling::Silent;
            }
            asked |= writer.asked < flush;
            writer.ask(flush, now);
            settling = Settling::Waiting {
                flush: flush,
                asked: asked,
            };
        }

        settling
    }

    /// Drops writers whose connection has been gone for the grace, or that have owed a flush for
    /// `OWED_LIMIT`, and a recalled holder of the whole lease past its deadline.
    fn expire(&mut self, now: Instant) {
        if let (Some(holder), Some((_, deadline))) = (self.whole.clone(), self.recall_deadline)
            && now >= deadline
        {
            self.lose(&holder, now);
        }
        let gone: Vec<(String, Instant)> = self
            .writers
            .iter()
            .filter_map(|(client_id, writer)| {
                let left = (!writer.connected).then_some(writer.seen + GRACE);
                let owed = writer.owes_since.map(|since| since + OWED_LIMIT);
                let at = left.into_iter().chain(owed).min()?;

                (now >= at).then(|| (client_id.clone(), at))
            })
            .collect();
        for (client_id, at) in gone {
            self.lose(&client_id, at);
        }
        self.away.retain(|_, at| now < *at + AWAY_LIMIT);
    }

    /// Recalls the delegations on `dirs`. A holder silent for the grace loses its place, and
    /// with it every delegation it held. True while one of them is still held.
    pub fn recall_delegations(&mut self, dirs: HashSet<Ino>, now: Instant) -> bool {
        self.expire(now);
        let mut waiting = false;
        for dir in dirs {
            let Some(holder) = self.delegations.get(&dir).map(|d| d.holder.clone()) else {
                continue;
            };
            let silent = self
                .writers
                .get(&holder)
                .is_none_or(|writer| now >= writer.seen + GRACE);
            if silent {
                self.lose(&holder, now);
            } else if let Some(delegation) = self.delegations.get_mut(&dir) {
                delegation.recalled = true;
                waiting = true;
            }
        }

        waiting
    }

    /// `remove` for a writer that went silent, and may come back.
    fn lose(&mut self, client_id: &str, at: Instant) {
        self.remove(client_id, at);
        self.away.insert(client_id.to_string(), at);
    }

    /// Takes a writer out, with its delegations. When it was not the holder, the quiet time
    /// before the whole lease comes back starts at `at`.
    fn remove(&mut self, client_id: &str, at: Instant) {
        self.writers.remove(client_id);
        self.delegations
            .retain(|_, delegation| delegation.holder != client_id);
        if self.whole.as_deref() == Some(client_id) {
            self.whole = None;
            self.exclusive = None;
            self.recalled = false;
            self.recall_deadline = None;
        } else {
            self.other_at = Some(self.other_at.map_or(at, |before| before.max(at)));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proto::ROOT_INO;
    use crate::server::table::{Owner, Place};

    const SECOND: Duration = Duration::from_secs(1);

    fn create(parent: Ino, name: &str, ino: Ino, kind: Kind) -> LogOp {
        LogOp::Change(Op::Create {
            parent: parent,
            name: name.as_bytes().to_vec(),
            ino: ino,
            kind: kind,
            mode: 0o755,
            uid: 0,
            gid: 0,
            target: None,
            mtime_ns: 0,
        })
    }

    /// A disk with `/d2/d3`, and writers a and b sharing it.
    fn shared_by_two(start: Instant) -> (LeaseTable, Table) {
        let owner = Owner {
            mode: 0o755,
            uid: 0,
            gid: 0,
        };
        let mut table = Table::fresh("d", owner, 0);
        let place = Place {
            time_ns: 0,
            obj: 1,
            data_base: 0,
        };
        table
            .apply(&create(ROOT_INO, "d2", 2, Kind::Dir), &place)
            .unwrap();
        table.apply(&create(2, "d3", 3, Kind::Dir), &place).unwrap();
        let mut leases = LeaseTable::default();
        leases.join("a", 1, Resume::Nothing, false, WriteMode::Auto, start);
        leases.share("a", 1, start);
        leases.join("b", 2, Resume::Nothing, false, WriteMode::Auto, start);

        (leases, table)
    }

    #[test]
    fn delegations_are_granted_recalled_released_and_passed_over() {
        let start = Instant::now();
        let (mut leases, table) = shared_by_two(start);
        let mkdir = [create(ROOT_INO, "d2", 0, Kind::Dir)];
        let made = Grants {
            held: Vec::new(),
            made: vec![0],
            reserve: true,
        };
        assert_eq!(leases.grants("a", &mkdir, &table), Some(made));
        leases.grant("a", &[2]);
        leases.pooled("a");
        let inside = [create(3, "f", 0, Kind::File)];
        let held = Grants {
            held: vec![2],
            made: Vec::new(),
            reserve: true,
        };
        assert_eq!(leases.grants("a", &inside, &table), Some(held));
        assert!(!leases.conflicts(Some("a"), &inside, &table, start));
        assert!(!leases.wanted("a"));

        assert!(leases.conflicts(Some("b"), &inside, &table, start + SECOND));
        assert!(leases.wanted("a") && !leases.wanted("b"));
        assert_eq!(leases.recalled("a"), vec![2]);
        leases.release("b", 2, &[2]);
        assert_eq!(leases.delegations(), 1);
        leases.release("a", 1, &[2]);
        assert!(!leases.conflicts(Some("b"), &inside, &table, start + SECOND));

        leases.grant("a", &[3]);
        let remove = LogOp::Change(Op::Unlink {
            parent: 2,
            name: b"d3".to_vec(),
        });
        assert!(leases.conflicts(Some("b"), &[remove], &table, start + SECOND));
        leases.release("a", 1, &[3]);
        leases.grant("a", &[3]);
        let move_out = LogOp::Change(Op::Rename {
            parent: ROOT_INO,
            name: b"d2".to_vec(),
            new_parent: ROOT_INO,
            new_name: b"moved".to_vec(),
        });
        assert!(leases.conflicts(None, &[move_out], &table, start + SECOND));
        assert_eq!(leases.recalled("a"), vec![3]);
        leases.touch("b", 2, start + 2 * SECOND + GRACE);
        assert!(!leases.conflicts(Some("b"), &inside, &table, start + 2 * SECOND + GRACE));
        assert_eq!((leases.writers(), leases.delegations()), (1, 0));
        assert!(!leases.writes("a", 1));
    }

    #[test]
    fn delegations_come_back_after_a_reconnect_or_not_at_all() {
        let start = Instant::now();
        let (mut leases, _) = shared_by_two(start);
        leases.grant("a", &[2]);
        leases.leave("a", 1, false, start + SECOND);
        let back = Resume::Delegations(&[2]);
        assert_eq!(
            leases.join("a", 3, back, true, WriteMode::Auto, start + 2 * SECOND),
            Join::Lease(Lease::Shared)
        );
        assert_eq!(leases.delegations(), 1);

        leases.leave("a", 3, false, start + 2 * SECOND);
        leases.busy(start + 2 * SECOND + GRACE);
        assert_eq!(leases.delegations(), 0);
        assert_eq!(
            leases.join(
                "a",
                4,
                back,
                true,
                WriteMode::Auto,
                start + 3 * SECOND + GRACE
            ),
            Join::Lease(Lease::ReadOnly)
        );
        assert!(!leases.writes("a", 4));
        assert_eq!(
            leases.join(
                "a",
                5,
                back,
                false,
                WriteMode::Auto,
                start + 3 * SECOND + GRACE
            ),
            Join::Lease(Lease::Shared)
        );
        assert_eq!(leases.recalled("a"), Vec::<Ino>::new());
        assert_eq!(leases.delegations(), 1);
    }

    #[test]
    fn dead_holder_loses_the_lease_after_the_grace() {
        let start = Instant::now();
        let mut leases = LeaseTable::default();
        assert_eq!(
            leases.join("a", 1, Resume::Nothing, false, WriteMode::Auto, start),
            Join::Lease(Lease::Whole)
        );
        leases.leave("a", 1, false, start + SECOND);
        assert!(!leases.writes("a", 1));
        assert_eq!(
            leases.join(
                "b",
                2,
                Resume::Nothing,
                false,
                WriteMode::Auto,
                start + 2 * SECOND
            ),
            Join::Wait(start + SECOND + GRACE)
        );
        assert_eq!(
            leases.join(
                "a",
                3,
                Resume::Whole,
                false,
                WriteMode::Auto,
                start + 3 * SECOND
            ),
            Join::Lease(Lease::Whole)
        );
        leases.leave("a", 3, false, start + 3 * SECOND);
        assert_eq!(
            leases.join(
                "b",
                4,
                Resume::Nothing,
                false,
                WriteMode::Auto,
                start + 3 * SECOND + GRACE
            ),
            Join::Lease(Lease::Whole)
        );
        assert_eq!(
            leases.join(
                "a",
                5,
                Resume::Whole,
                false,
                WriteMode::Auto,
                start + 4 * SECOND + GRACE
            ),
            Join::Lease(Lease::ReadOnly)
        );
        assert!(!leases.writes("a", 5));
        assert_eq!(leases.whole(), Some("b"));
    }

    #[test]
    fn recall_shares_and_the_last_writer_gets_the_whole_lease_back() {
        let start = Instant::now();
        let mut leases = LeaseTable::default();
        assert_eq!(
            leases.join("a", 1, Resume::Nothing, false, WriteMode::Auto, start),
            Join::Lease(Lease::Whole)
        );
        assert_eq!(leases.poll("a", 1, start + SECOND), (Lease::Whole, false));
        assert_eq!(
            leases.join(
                "b",
                2,
                Resume::Nothing,
                false,
                WriteMode::Auto,
                start + SECOND
            ),
            Join::Wait(start + SECOND + GRACE)
        );
        assert_eq!(leases.poll("a", 1, start + SECOND), (Lease::Whole, true));
        assert!(leases.wanted("a") && !leases.wanted("b"));
        assert_eq!(
            leases.poll("b", 2, start + SECOND),
            (Lease::ReadOnly, false)
        );
        leases.share("a", 1, start + SECOND);
        assert!(!leases.wanted("a"));
        assert_eq!(
            leases.join(
                "b",
                2,
                Resume::Nothing,
                false,
                WriteMode::Auto,
                start + SECOND
            ),
            Join::Lease(Lease::Shared)
        );
        assert_eq!(
            leases.poll("a", 1, start + 2 * SECOND),
            (Lease::Shared, false)
        );
        assert_eq!(leases.writers(), 2);

        leases.leave("b", 2, true, start + 3 * SECOND);
        assert_eq!(
            leases.poll("a", 1, start + 12 * SECOND),
            (Lease::Shared, false)
        );
        assert_eq!(
            leases.poll("a", 1, start + 3 * SECOND + REGRANT_AFTER),
            (Lease::Whole, false)
        );
        assert_eq!(leases.whole(), Some("a"));
    }

    #[test]
    fn flush_waits_for_every_writer_and_passes_over_a_silent_one() {
        let start = Instant::now();
        let mut leases = LeaseTable::default();
        leases.join("a", 1, Resume::Nothing, false, WriteMode::Auto, start);
        leases.share("a", 1, start);
        assert_eq!(
            leases.join("b", 2, Resume::Nothing, false, WriteMode::Auto, start),
            Join::Lease(Lease::Shared)
        );
        let flush = leases.ask_flush(start);
        assert!(leases.wanted("a") && leases.wanted("b"));
        assert_eq!(leases.flush_due("a", 1), Some(flush));
        assert_eq!(leases.flush_due("a", 9), None);
        leases.join(
            "c",
            3,
            Resume::Nothing,
            false,
            WriteMode::Auto,
            start + SECOND,
        );
        assert_eq!(leases.flush_due("c", 3), None);
        assert_eq!(leases.unflushed(flush, start + SECOND), Some(start + GRACE));

        leases.flushed("a", 1, flush, start);
        leases.leave("b", 2, false, start + SECOND);
        leases.join(
            "b",
            4,
            Resume::Nothing,
            false,
            WriteMode::Auto,
            start + 2 * SECOND,
        );
        assert_eq!(leases.flush_due("b", 4), Some(flush));
        assert_eq!(
            leases.unflushed(flush, start + 2 * SECOND),
            Some(start + 2 * SECOND + GRACE)
        );
        leases.flushed("b", 4, flush, start);
        assert_eq!(leases.unflushed(flush, start + 2 * SECOND), None);
        assert!(!leases.wanted("a") && !leases.wanted("b") && !leases.wanted("c"));

        let next = leases.ask_flush(start);
        leases.touch("a", 1, start + 3 * SECOND);
        leases.flushed("a", 1, next, start);
        leases.flushed("c", 3, next, start);
        assert_eq!(
            leases.unflushed(next, start + 3 * SECOND),
            Some(start + 2 * SECOND + GRACE)
        );
        assert_eq!(leases.unflushed(next, start + 2 * SECOND + GRACE), None);
        assert!(!leases.writes("b", 4));
        assert_eq!(leases.writers(), 2);
    }

    /// A writer whose heartbeat runs and that never answers a flush holds edits up for
    /// `OWED_LIMIT`, counted from when it was asked, whatever is asked meanwhile and whether it
    /// reconnects; then it loses its place. One that goes on shipping keeps it.
    #[test]
    fn a_writer_that_owes_a_flush_loses_its_place() {
        let start = Instant::now();
        let (mut leases, _) = shared_by_two(start);
        let slow = Resume::Nothing;
        leases.join("slow", 3, slow, false, WriteMode::Auto, start);
        let mut asked = 0;
        for second in 0..200 {
            let now = start + second * SECOND;
            for (client, connection) in [("a", 1), ("slow", 3)] {
                leases.touch(client, connection, now);
            }
            leases.touch("b", 2, now);
            if second == 60 {
                leases.leave("b", 2, false, now);
                leases.join("b", 2, Resume::Nothing, false, WriteMode::Auto, now);
            }
            if second % 50 == 0 {
                leases.shipped("slow", now);
            }
            if second < 10 || second % 20 == 0 {
                let settling = leases.hold(9, Some("a"), now);
                asked += usize::from(matches!(settling, Settling::Waiting { asked: true, .. }));
                assert!(!leases.settled(9, Some("a"), now), "at {second} s");
            }
            leases.tick(now);
            assert_eq!(leases.writes("b", 2), now < start + OWED_LIMIT, "{second}");
            assert!(leases.writes("slow", 3), "it ships, at {second} s");
        }
        assert!(asked > 1, "a hold that ran out asked again");

        let now = start + 200 * SECOND;
        leases.hold(9, Some("a"), now);
        let due = leases.flush_due("slow", 3).unwrap();
        leases.flushed("slow", 3, due, now);
        assert_eq!(leases.hold(9, Some("a"), now), Settling::Done);
        assert!(leases.edited_without(9, "b", 0), "b is told what it lost");
        assert!(leases.writes("a", 1), "the editor owes itself nothing");
        leases.touch("slow", 3, now + 2 * OWED_LIMIT);
        leases.tick(now + 2 * OWED_LIMIT);
        assert!(leases.writes("slow", 3), "nothing is owed any more");
    }

    /// A mount whose connections break quickly says `Hello` on several: one that comes late takes neither
    /// the place of a later one nor what it holds.
    #[test]
    fn a_late_hello_takes_nothing_from_a_later_one() {
        let now = Instant::now();
        let mut leases = LeaseTable::default();
        let mut join = |connection: u64, resume: Resume, stale: bool| {
            leases.join("a", connection, resume, stale, WriteMode::Auto, now)
        };
        assert_eq!(join(1, Resume::Nothing, false), Join::Lease(Lease::Whole));
        assert_eq!(join(3, Resume::Whole, false), Join::Lease(Lease::Whole));
        assert_eq!(join(2, Resume::Whole, true), Join::Late);
        assert!(leases.writes("a", 3) && !leases.writes("a", 2));
        assert_eq!(leases.whole(), Some("a"));
        leases.leave("a", 2, false, now);
        assert!(leases.writes("a", 3));
    }

    /// A rule goes ahead once every writer committed what it held, but for a silent one, whose data for
    /// a hidden file counts as lost whenever it comes.
    #[test]
    fn a_rule_waits_for_every_writer_that_answers() {
        let start = Instant::now();
        let mut leases = LeaseTable::default();
        for (client, connection) in [("a", 1), ("b", 2)] {
            leases.join(
                client,
                connection,
                Resume::Nothing,
                false,
                WriteMode::Auto,
                start,
            );
            leases.share("a", 1, start);
        }
        assert!(!leases.holds_all(start), "nobody asked yet");
        assert!(!leases.hold_all(start));
        assert_eq!(leases.held("a", 1, start), [ROOT_INO]);
        leases.flushed("a", 1, 1, start);
        assert!(!leases.hold_all(start), "b has yet to answer");
        let later = start + GRACE - Duration::from_millis(1);
        leases.touch("a", 1, later);
        assert!(!leases.holds_all(later));
        leases.flushed("b", 2, 1, later);
        assert!(leases.holds_all(later));
        assert!(!leases.holds_all(start + HOLD), "it ran out");

        let silent = start + 3 * GRACE;
        leases.touch("a", 1, silent);
        assert!(!leases.hold_all(silent));
        leases.flushed("a", 1, 2, silent);
        assert!(leases.hold_all(silent), "b is not waited for");
        leases.note_hidden(&HashSet::from([7, 8]), true);
        leases.note_hidden(&HashSet::from([8]), false);
        assert!(leases.edited_without(7, "a", 0) && leases.edited_without(7, "b", 0));
        assert!(!leases.edited_without(8, "b", 0));
    }

    /// An edit goes ahead once every other writer committed what it held and holds back its
    /// writes: at once without one, never past the hold's time or beside a newcomer, and it
    /// takes no silent writer's place.
    #[test]
    fn an_edit_waits_for_every_other_writer() {
        let start = Instant::now();
        let join = |leases: &mut LeaseTable, client: &str, connection: u64, now: Instant| {
            leases.join(
                client,
                connection,
                Resume::Nothing,
                false,
                WriteMode::Auto,
                now,
            )
        };
        let waiting = |flush: u64, asked: bool| Settling::Waiting {
            flush: flush,
            asked: asked,
        };
        let mut leases = LeaseTable::default();
        join(&mut leases, "a", 1, start);
        assert_eq!(leases.hold(9, Some("a"), start), Settling::Done);
        assert!(leases.settled(9, Some("a"), start));
        leases.unhold(9, Some("a"), false);

        leases.share("a", 1, start);
        join(&mut leases, "b", 2, start);
        assert!(!leases.settled(9, Some("a"), start));
        assert_eq!(leases.hold(9, Some("a"), start), waiting(1, true));
        assert_eq!(leases.hold(9, Some("a"), start), waiting(1, false));
        assert!(leases.wanted("b") && !leases.wanted("a"));
        assert_eq!(leases.held("b", 2, start), [9]);
        assert!(leases.held("a", 1, start).is_empty());
        leases.flushed("b", 2, 1, start);
        assert_eq!(leases.hold(9, Some("a"), start), Settling::Done);
        assert!(leases.settled(9, Some("a"), start));
        assert!(!leases.settled(8, Some("a"), start));
        assert!(!leases.settled(9, None, start), "the hold is of another");
        assert!(!leases.settled(9, Some("a"), start + HOLD), "it ran out");

        join(&mut leases, "c", 3, start);
        assert!(
            !leases.settled(9, Some("a"), start),
            "a newcomer was not asked"
        );
        assert_eq!(leases.hold(9, Some("a"), start), waiting(1, true));
        leases.flushed("c", 3, 1, start);
        assert_eq!(leases.hold(9, Some("a"), start), Settling::Done);
        leases.unhold(9, Some("a"), true);
        assert!(leases.wanted("b"), "b still holds its writes back");
        assert!(leases.held("b", 2, start).is_empty());
        assert!(!leases.wanted("b"));
        assert!(!leases.edited_without(9, "b", 0) && leases.edited_without(9, "d", 0));

        let later = start + GRACE;
        leases.touch("b", 2, later);
        assert_eq!(leases.hold(9, Some("a"), later), Settling::Silent);
        assert!(leases.writes("c", 3), "a silent writer keeps its place");
        leases.leave("c", 3, false, later);
        leases.touch("a", 1, later + GRACE);
        assert_eq!(
            leases.settle_others(0, "b", later + GRACE),
            waiting(3, true)
        );
        leases.flushed("a", 1, 3, start);
        assert_eq!(leases.settle_others(3, "b", later + GRACE), Settling::Done);
    }

    /// The one left waits `AWAY_LIMIT` for a writer that went silent, and `REGRANT_AFTER` for one
    /// that came back and then said goodbye.
    #[test]
    fn a_silent_writer_finds_its_place_again() {
        let start = Instant::now();
        let (mut leases, _) = shared_by_two(start);
        leases.grant("a", &[2]);
        leases.leave("a", 1, false, start);
        let gone = start + GRACE;
        let last = gone + AWAY_LIMIT - SECOND;
        assert_eq!(leases.poll("b", 2, last), (Lease::Shared, false));
        assert!(!leases.knows("a"));
        let back = Resume::Delegations(&[2]);
        assert_eq!(
            leases.join("a", 3, back, false, WriteMode::Auto, last),
            Join::Lease(Lease::Shared)
        );
        assert_eq!(leases.delegation_holder(2), Some("a"));
        leases.leave("a", 3, true, last);
        assert_eq!(
            leases.poll("b", 2, last + REGRANT_AFTER),
            (Lease::Whole, false)
        );

        let (mut leases, _) = shared_by_two(start);
        leases.leave("a", 1, false, start);
        assert_eq!(leases.poll("b", 2, gone + AWAY_LIMIT).0, Lease::Whole);
    }

    #[test]
    fn silent_holder_is_passed_over_when_recalled() {
        let start = Instant::now();
        let mut leases = LeaseTable::default();
        assert_eq!(
            leases.join("a", 1, Resume::Nothing, false, WriteMode::Auto, start),
            Join::Lease(Lease::Whole)
        );
        assert_eq!(leases.recall(start + SECOND), Some(start + GRACE));
        assert_eq!(leases.recall(start + GRACE), None);
        assert!(!leases.writes("a", 1));
        assert_eq!(
            leases.poll("a", 1, start + 8 * SECOND),
            (Lease::ReadOnly, false)
        );
        assert!(!leases.busy(start + 8 * SECOND));
    }

    /// A recalled holder that stays alive without shipping loses the whole lease `GRACE` after
    /// the recall. One that ships gets `GRACE` more per commit, up to `SHIP_LIMIT`.
    #[test]
    fn recalled_holder_has_a_deadline() {
        let start = Instant::now();
        let mut leases = LeaseTable::default();
        leases.join("a", 1, Resume::Nothing, false, WriteMode::Auto, start);
        leases.touch("a", 1, start + SECOND);
        assert_eq!(leases.recall(start + SECOND), Some(start + SECOND + GRACE));
        leases.touch("a", 1, start + 4 * SECOND);
        assert_eq!(
            leases.poll("a", 1, start + 5 * SECOND),
            (Lease::Whole, true)
        );
        assert_eq!(leases.recall(start + SECOND + GRACE), None);
        assert!(!leases.writes("a", 1));
        assert_eq!(leases.poll("a", 1, start + 7 * SECOND).0, Lease::ReadOnly);

        let mut leases = LeaseTable::default();
        leases.join("b", 2, Resume::Nothing, false, WriteMode::Auto, start);
        leases.recall(start);
        for second in 1..60 {
            let now = start + second * SECOND;
            leases.touch("b", 2, now);
            leases.shipped("b", now);
            leases.tick(now);
            let kept = leases.writes("b", 2);
            assert_eq!(kept, now < start + SHIP_LIMIT, "at {second} s");
        }
    }

    #[test]
    fn a_holder_the_server_keeps_waiting_loses_no_time() {
        let start = Instant::now();
        let at = |secs: u64| start + SECOND * secs as u32;
        let mut leases = LeaseTable::default();
        leases.join("a", 1, Resume::Nothing, false, WriteMode::Auto, start);
        assert!(leases.recall(start).is_some());
        for secs in 1..=60 {
            leases.touch("a", 1, at(secs));
            leases.stalled("a", at(secs));
            assert!(leases.recall(at(secs)).is_some(), "passed over at {secs} s");
        }
        leases.touch("a", 1, at(64));
        assert!(leases.recall(at(64)).is_some());
        leases.touch("a", 1, at(65));
        assert_eq!(
            leases.recall(at(65)),
            None,
            "it has the usual time after that"
        );
    }

    #[test]
    fn exclusive_holder_keeps_others_out_until_forced_or_gone() {
        let start = Instant::now();
        let mut leases = LeaseTable::default();
        let join = |leases: &mut LeaseTable, client: &str, connection, mode, at| {
            leases.join(client, connection, Resume::Nothing, false, mode, at)
        };
        assert_eq!(
            join(&mut leases, "a", 1, WriteMode::Exclusive, start),
            Join::Lease(Lease::Whole)
        );
        assert_eq!(leases.exclusive(), Some("a"));
        assert_eq!(
            join(&mut leases, "b", 2, WriteMode::Auto, start),
            Join::Lease(Lease::ReadOnly)
        );
        assert!(!leases.knows("b"));
        assert_eq!(
            join(&mut leases, "c", 3, WriteMode::Exclusive, start),
            Join::Busy
        );
        assert_eq!(
            leases.join("a", 4, Resume::Whole, false, WriteMode::Exclusive, start),
            Join::Lease(Lease::Whole)
        );
        assert_eq!(
            join(&mut leases, "c", 5, WriteMode::Force, start),
            Join::Lease(Lease::Whole)
        );
        assert_eq!((leases.exclusive(), leases.writers()), (Some("c"), 1));
        leases.leave("c", 5, false, start);
        assert_eq!(leases.exclusive(), Some("c"));
        leases.tick(start + GRACE);
        assert_eq!(leases.exclusive(), None);
        assert_eq!(
            join(&mut leases, "b", 6, WriteMode::Auto, start + GRACE),
            Join::Lease(Lease::Whole)
        );
        assert_eq!(
            join(&mut leases, "a", 7, WriteMode::Exclusive, start + GRACE),
            Join::Busy
        );
    }
}
