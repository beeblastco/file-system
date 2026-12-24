//! A commit that takes each of its changes alone (`Request::CommitEach`): how a mount sends what is
//! left of its queue once the server refused one of its changes for good.
//!
//! A change is taken only for what it was made on. Each name in it has to lead to the inode it led
//! to in the mount when the program made the change, so whatever came after a refused change and
//! relied on it is refused with it, and hits no other file. A file that misses bytes (`short`)
//! takes no more, and no other file's place, until it was emptied: what is written then is whole.

use super::conn::{IncomingOp, confine, inbound, log_ops};
use super::disk::{DiskLimits, number_creates};
use super::table::{LogOp, Place, Refusal, Table};
use crate::proto::{ANY_INO, Ino};
use std::collections::HashSet;

/// What the disk has room for, and what else it refuses: a change of names a mount may not make.
pub struct Room<'a> {
    pub admits: &'a dyn Fn(&Table, &LogOp) -> Result<(), Refusal>,
    pub bytes: u64,
    pub limits: DiskLimits,
}

/// What was taken, and by their place in the commit the changes that were not, each with why. A
/// size to grow to can be refused while the rest of its change is taken.
#[derive(Default)]
pub struct Taken<'a> {
    pub ops: Vec<IncomingOp<'a>>,
    pub refused: Vec<(u32, i32)>,
    pub short: HashSet<Ino>,
}

/// Takes what it can of `ops` on `table`. `was` holds for each the inodes its names led to, `shared`
/// and `root` are as for any commit.
pub fn take<'a>(
    ops: Vec<IncomingOp<'a>>,
    was: &[(Ino, Ino)],
    short: Vec<Ino>,
    table: &Table,
    room: &Room,
    (root, shared): (Option<Ino>, bool),
) -> Taken<'a> {
    let runs = append_runs(&ops);
    let mut taken = Taken {
        short: short.into_iter().collect(),
        ..Taken::default()
    };
    let mut now = (table.clone(), room.bytes);
    for (index, mut op) in ops.into_iter().enumerate() {
        let place = index as u32;
        let was = was.get(index).copied().unwrap_or((ANY_INO, ANY_INO));
        let was = (inbound(root, was.0), inbound(root, was.1));
        let mut tried = try_one(
            &mut op,
            was,
            runs[index],
            &taken.short,
            &now,
            room,
            (root, shared),
        );
        if let (Err(refusal), IncomingOp::SetAttr { ino, size, .. }) = (&tried, &mut op)
            && refusal.code == libc::EDQUOT
            && size.take().is_some()
        {
            // The rest of the change stands without the size.
            taken.refused.push((place, refusal.code));
            taken.short.insert(*ino);
            tried = try_one(&mut op, was, 0, &taken.short, &now, room, (root, shared));
        }
        match tried {
            Ok(next) => {
                if let IncomingOp::SetAttr {
                    ino, size: Some(0), ..
                } = &op
                {
                    taken.short.remove(ino);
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

/// The table and the bytes it holds once `op` is in, or why it is not taken.
fn try_one(
    op: &mut IncomingOp,
    was: (Ino, Ino),
    run: u64,
    short: &HashSet<Ino>,
    (table, bytes): &(Table, u64),
    room: &Room,
    (root, shared): (Option<Ino>, bool),
) -> Result<(Table, u64), Refusal> {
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
    let same = |was: Ino, is: Ino| was == ANY_INO || was == is;
    if !same(was.0, first) || !same(was.1, second) {
        return Err(Refusal::new(
            libc::ECANCELED,
            "the change builds on one that was refused",
        ));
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
    if lacks || over(room.limits.bytes, *bytes, bytes.saturating_add(run)) {
        return Err(full());
    }
    let (mut logged, _) = log_ops(vec![op.clone()], table, shared);
    number_creates(&mut logged, table.next_ino);
    let place = Place {
        time_ns: 0,
        obj: 0,
        data_base: 0,
    };
    let mut next = table.clone();
    for op in &logged {
        (room.admits)(&next, op)?;
        next.apply(op, &place)?;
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
    if over(room.limits.bytes, *bytes, after)
        || over(room.limits.inodes, inodes(table), inodes(&next))
    {
        return Err(full());
    }

    Ok((next, after))
}

/// For each op the bytes of all the appends it starts, one after the other to one file: they go in
/// together or not at all. 0 for any other op.
fn append_runs(ops: &[IncomingOp]) -> Vec<u64> {
    let mut runs = vec![0; ops.len()];
    let mut start: Option<(usize, Ino)> = None;
    for (index, op) in ops.iter().enumerate() {
        let IncomingOp::Append { ino, data } = op else {
            start = None;
            continue;
        };
        let first = match start {
            Some((first, file)) if file == *ino => first,
            _ => index,
        };
        start = Some((first, *ino));
        runs[first] += data.len() as u64;
    }

    runs
}

fn over(max: Option<u64>, before: u64, after: u64) -> bool {
    max.is_some_and(|max| after > max && after > before)
}
