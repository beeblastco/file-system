//! Tar headers for exporting a disk: POSIX ustar, with a pax header first for what ustar cannot
//! hold (a long path or link target, a size of 8 GiB or more, a large uid or gid).

use crate::proto::Kind;
use std::fmt::Write;

pub const BLOCK: usize = 512;
const MAX_NAME: usize = 100;
const MAX_OCTAL_7: u64 = 0o7777777;
const MAX_OCTAL_11: u64 = 0o77777777777;

/// One entry of the archive: its path inside it (a directory's ends with `/`), its kind,
/// permission bits, owner, size (files only), mtime in seconds and a symlink's target.
pub struct Entry<'a> {
    pub path: &'a str,
    pub kind: Kind,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub size: u64,
    pub mtime: i64,
    pub target: &'a [u8],
}

/// The header blocks of `entry`: a pax header when needed, then the ustar header. The file's
/// bytes follow, padded with `padding`.
pub fn header(entry: &Entry) -> Vec<u8> {
    let mut records = String::new();
    if entry.path.len() > MAX_NAME {
        records.push_str(&record("path", entry.path));
    }
    let target = String::from_utf8_lossy(entry.target);
    if entry.target.len() > MAX_NAME {
        records.push_str(&record("linkpath", &target));
    }
    if entry.size > MAX_OCTAL_11 {
        records.push_str(&record("size", &entry.size.to_string()));
    }
    for (key, id) in [("uid", entry.uid), ("gid", entry.gid)] {
        if u64::from(id) > MAX_OCTAL_7 {
            records.push_str(&record(key, &id.to_string()));
        }
    }
    let mut out = Vec::new();
    if !records.is_empty() {
        let pax = Entry {
            path: "pax",
            kind: Kind::File,
            mode: 0o644,
            uid: 0,
            gid: 0,
            size: records.len() as u64,
            mtime: entry.mtime,
            target: &[],
        };
        out.extend_from_slice(&ustar(&pax, b'x'));
        out.extend_from_slice(records.as_bytes());
        out.resize(out.len() + padding(records.len() as u64), 0);
    }
    let flag = match entry.kind {
        Kind::Dir => b'5',
        Kind::File => b'0',
        Kind::Symlink => b'2',
        // tar has no socket type: the export leaves sockets and whiteouts out before this.
        Kind::Fifo | Kind::Socket | Kind::Whiteout => b'6',
    };
    out.extend_from_slice(&ustar(entry, flag));

    out
}

/// Zeros that fill the last block of `size` bytes.
pub fn padding(size: u64) -> usize {
    (BLOCK - (size % BLOCK as u64) as usize) % BLOCK
}

/// One pax record: `<length> <key>=<value>\n`, where the length counts itself.
fn record(key: &str, value: &str) -> String {
    let rest = key.len() + value.len() + 3;
    let mut length = rest + 1;
    while length != rest + length.to_string().len() {
        length = rest + length.to_string().len();
    }

    format!("{length} {key}={value}\n")
}

/// A ustar header block; fields too long for it are cut, a pax record before it holds them.
fn ustar(entry: &Entry, flag: u8) -> [u8; BLOCK] {
    let mut block = [0u8; BLOCK];
    let put = |block: &mut [u8; BLOCK], at: usize, len: usize, bytes: &[u8]| {
        let cut = bytes.len().min(len);
        block[at..at + cut].copy_from_slice(&bytes[..cut]);
    };
    let octal = |value: u64, width: usize| {
        let mut text = String::new();
        let _ = write!(text, "{:0width$o}", value, width = width - 1);
        text.into_bytes()
    };
    put(&mut block, 0, MAX_NAME, entry.path.as_bytes());
    put(
        &mut block,
        100,
        8,
        &octal(u64::from(entry.mode & 0o7777), 8),
    );
    put(
        &mut block,
        108,
        8,
        &octal(u64::from(entry.uid).min(MAX_OCTAL_7), 8),
    );
    put(
        &mut block,
        116,
        8,
        &octal(u64::from(entry.gid).min(MAX_OCTAL_7), 8),
    );
    put(
        &mut block,
        124,
        12,
        &octal(entry.size.min(MAX_OCTAL_11), 12),
    );
    let mtime = u64::try_from(entry.mtime).unwrap_or(0).min(MAX_OCTAL_11);
    put(&mut block, 136, 12, &octal(mtime, 12));
    block[148..156].fill(b' ');
    block[156] = flag;
    put(&mut block, 157, MAX_NAME, entry.target);
    put(&mut block, 257, 8, b"ustar\x0000");
    let sum: u32 = block.iter().map(|byte| u32::from(*byte)).sum();
    put(&mut block, 148, 8, &octal(u64::from(sum), 7));
    block[154] = 0;

    block
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pax_records_count_their_own_length() {
        assert_eq!(record("path", "a"), "9 path=a\n");
        let long = "x".repeat(95);
        let line = record("path", &long);
        assert_eq!(line.len().to_string(), line.split(' ').next().unwrap());
        assert_eq!(padding(0), 0);
        assert_eq!(padding(1), 511);
    }
}
