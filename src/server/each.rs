//! A commit that takes each of its changes alone (`Request::CommitEach`): how a mount sends what is
//! left of its queue once the server refused one of its changes for good.
//!
//! A change is taken only for what it was made on. Each name in it has to lead to the inode it led
//! to in the mount when the program made the change, so whatever came after a refused change and
//! relied on it is refused with it, and hits no other file. A file that misses bytes (`short`)
//! takes no more, and no other file's place, until it was emptied: what is written then is whole.
//! And no file loses a name before its heir (`Was`) holds what it held: the last whole copy stays.

use super::conn::{IncomingOp, confine, inbound, log_ops};
use super::disk::{DiskLimits, number_creates};
use super::exclude::Placed;
use super::table::{LogOp, Place, Refusal, Table};
use crate::proto::{Ino, UNKNOWN, Was};
use std::collections::HashSet;

/// Refuses a change of names that a mount may not make. Answers where the excluded prefixes are after
/// it, None for where they were.
type Admits<'a> = &'a dyn Fn(Option<&Placed>, &Table, &LogOp) -> Result<Option<Placed>, Refusal>;

/// What the disk has room for, and what else it refuses.
pub struct Room<'a> {
    pub admits: Admits<'a>,
    pub bytes: u64,
    pub limits: DiskLimits,
    pub placed: Option<Placed>,
    /// The commit was taken before.
    pub resent: bool,
}

/// The disk with what was taken so far.
#[derive(Clone)]
struct Now {
    bytes: u64,
    placed: Option<Placed>,
    table: Table,
}

/// What was taken, and by their place in the commit the changes that were not, each with why. A
/// size to grow to can be refused while the rest of its change is taken.
#[derive(Default)]
pub struct Taken<'a> {
    pub ops: Vec<IncomingOp<'a>>,
    pub refused: Vec<(u32, i32)>,
    pub short: HashSet<Ino>,
}

/// Takes what it can of `ops` on `table`. `was` holds for each what it was made on, `shared` and
/// `root` are as for any commit.
pub fn take<'a>(
    ops: Vec<IncomingOp<'a>>,
    was: &[Was],
    short: Vec<Ino>,
    table: &Table,
    room: &Room,
    (root, shared): (Option<Ino>, bool),
) -> Taken<'a> {
    let runs = runs(&ops);
    // The changes before this place go in with the cut that began their run.
    let mut paid = 0;
    let mut taken = Taken {
        short: short.into_iter().collect(),
        ..Taken::default()
    };
    let mut now = Now {
        bytes: room.bytes,
        placed: room.placed.clone(),
        table: table.clone(),
    };
    for (index, mut op) in ops.into_iter().enumerate() {
        let place = index as u32;
        let was = was.get(index).copied().unwrap_or_default();
        let was = Was {
            first: inbound(root, was.first),
            second: inbound(root, was.second),
            heir: inbound(root, was.heir),
        };
        let mut tried = try_one(
            &mut op,
            was,
            (index >= paid).then_some(runs[index].0),
            &taken.short,
            &now,
            room,
            (root, shared),
        );
        if let (Err(refusal), IncomingOp::SetAttr { ino, size, .. }) = (&tried, &mut op)
            && [libc::EDQUOT, libc::ECANCELED].contains(&refusal.code)
            && size.take().is_some()
        {
            // The rest of the change stands without the size.
            taken.refused.push((place, refusal.code));
            taken.short.insert(*ino);
            tried = try_one(
                &mut op,
                was,
                Some(0),
                &taken.short,
                &now,
                room,
                (root, shared),
            );
        }
        match tried {
            Ok(next) => {
                if let IncomingOp::SetAttr {
                    ino, size: Some(0), ..
                } = &op
                {
                    taken.short.remove(ino);
                    paid = runs[index].1;
                }
                now = next;
                taken.ops.push(op);
            }
            Err(refusal) => {
                if let IncomingOp::Write { ino, .. } | IncomingOp::Append { ino, .. } = &op {
                    taken.short.insert(*ino);
                }
                taken.refused.push((place, refusal.code));
            }
        }
    }

    taken
}

/// What is known of `ops` when the server took them before and the answer was lost: any of them may
/// have been refused, and `short` miss bytes as before.
pub fn taken_before(ops: &[IncomingOp], short: Vec<Ino>) -> Taken<'static> {
    let written = ops.iter().filter_map(|op| match op {
        IncomingOp::Write { ino, .. } | IncomingOp::Append { ino, .. } => Some(*ino),
        _ => None,
    });

    Taken {
        ops: Vec::new(),
        refused: (0..ops.len() as u32).map(|at| (at, UNKNOWN)).collect(),
        short: short.into_iter().chain(written).collect(),
    }
}

/// The disk once `op` is in, or why it is not taken. `run` is how much the run it begins writes, None
/// for one that goes in with its run.
fn try_one(
    op: &mut IncomingOp,
    was: Was,
    run: Option<u64>,
    short: &HashSet<Ino>,
    now: &Now,
    room: &Room,
    (root, shared): (Option<Ino>, bool),
) -> Result<Now, Refusal> {
    let (table, bytes) = (&now.table, now.bytes);
    if let Some(root) = root {
        confine(root, table, std::slice::from_mut(op))?;
    }
    let full = || Refusal::new(libc::EDQUOT, "the disk is over its limit");
    let led = |parent: Ino, name: &[u8]| -> Result<Ino, Refusal> {
        Ok(table.dir(parent)?.get(name).copied().unwrap_or(0))
    };
    let (first, second) = match &*op {
        IncomingOp::Create { parent, name, .. }
        | IncomingOp::Link { parent, name, .. }
        | IncomingOp::Unlink { parent, name } => (led(*parent, name)?, 0),
        IncomingOp::Rename {
            parent,
            name,
            new_parent,
            new_name,
        }
        | IncomingOp::Exchange {
            parent,
            name,
            new_parent,
            new_name,
        } => (led(*parent, name)?, led(*new_parent, new_name)?),
        _ => (0, 0),
    };
    let builds = || Refusal::new(libc::ECANCELED, "the change builds on one that was refused");
    if (was.first, was.second) != (first, second) {
        return Err(builds());
    }
    let size = |ino: &Ino| table.usage_of(*ino).bytes;
    let (lacks, touched) = match &*op {
        IncomingOp::Rename { .. } => (
            second != 0 && second != first && short.contains(&first),
            None,
        ),
        IncomingOp::Exchange { .. } => (short.contains(&first) || short.contains(&second), None),
        IncomingOp::Write { ino, .. } | IncomingOp::Append { ino, .. } => {
            (short.contains(ino), Some(*ino))
        }
        IncomingOp::SetAttr {
            ino,
            size: Some(to),
            ..
        } => (short.contains(ino) && *to > size(ino), Some(*ino)),
        _ => (false, None),
    };
    if lacks {
        return Err(builds());
    }
    let cut = match &*op {
        IncomingOp::SetAttr {
            ino, size: Some(0), ..
        } => size(ino),
        _ => 0,
    };
    let grown = run.map(|run| bytes.saturating_sub(cut).saturating_add(run));
    if grown.is_some_and(|grown| over(room.limits.bytes, bytes, grown)) {
        return Err(full());
    }
    let (mut logged, _) = log_ops(vec![op.clone()], table, shared);
    number_creates(&mut logged, table.next_ino);
    let place = Place {
        time_ns: 0,
        obj: 0,
        data_base: 0,
    };
    let (mut next, mut placed) = (table.clone(), now.placed.clone());
    for op in &logged {
        placed = (room.admits)(placed.as_ref(), &next, op)?.or(placed);
        next.apply(op, &place)?;
    }
    // Itself under another name, or the file made in its place. That one has to be whole.
    let own = was.heir == first || was.heir == second;
    let there = next.inodes.contains_key(&was.heir)
        && (own || root.is_none_or(|root| next.inside(was.heir, root)));
    if was.heir != 0 && (!there || (short.contains(&was.heir) && !own)) {
        return Err(builds());
    }
    let touched: HashSet<Ino> = touched.into_iter().chain([first, second]).collect();
    let held = |table: &Table| {
        touched
            .iter()
            .map(|ino| table.usage_of(*ino).bytes)
            .sum::<u64>()
    };
    let after = (bytes + held(&next)).saturating_sub(held(table));
    let inodes = |table: &Table| table.inodes.len() as u64;
    if (run.is_some() && over(room.limits.bytes, bytes, after))
        || over(room.limits.inodes, inodes(table), inodes(&next))
    {
        return Err(full());
    }

    Ok(Now {
        bytes: after,
        placed: placed,
        table: next,
    })
}

/// The runs of changes that go in together or not at all: the appends to one file one after the other,
/// and a cut of a file to nothing with what is written to it right behind it, so a file that there is
/// no room to write anew keeps what it had. At the first change of each run how much the run writes
/// and where it ends.
fn runs(ops: &[IncomingOp]) -> Vec<(u64, usize)> {
    let mut runs = vec![(0, 0); ops.len()];
    let mut start = 0;
    while let Some(first) = ops.get(start) {
        let (ino, cut) = match first {
            IncomingOp::Append { ino, .. } => (ino, false),
            IncomingOp::SetAttr {
                ino, size: Some(0), ..
            } => (ino, true),
            _ => {
                start += 1;
                continue;
            }
        };
        let mut end = start + usize::from(cut);
        let mut size = 0u64;
        while let Some(op) = ops.get(end) {
            size = match op {
                IncomingOp::Append { ino: file, data } if file == ino => size + data.len() as u64,
                IncomingOp::Write {
                    ino: file,
                    offset,
                    data,
                } if cut && file == ino => size.max(offset.saturating_add(data.len() as u64)),
                IncomingOp::SetAttr {
                    ino: file,
                    size: to,
                    ..
                } if cut && file == ino && *to != Some(0) => to.unwrap_or(size),
                _ => break,
            };
            end += 1;
        }
        runs[start] = (size, end);
        start = end;
    }

    runs
}

fn over(max: Option<u64>, before: u64, after: u64) -> bool {
    max.is_some_and(|max| after > max && after > before)
}
