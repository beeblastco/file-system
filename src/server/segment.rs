//! Segment format. A segment object is a run of records, one per commit:
//! `magic u32 | header length u32 | data length u64 | crc32 u32 | header | data`, little endian.
//! The header is a bincode `Header`; the crc covers header and data.

use super::table::LogOp;
use crate::proto::Ino;
use serde::{Deserialize, Serialize};

pub const PREFIX_BYTES: usize = 20;

/// "FSL3": the last letter is the layout, see `check_layout`.
const MAGIC: u32 = 0x334c_5346;
const OLD_MAGIC: [u32; 2] = [0x314c_5346, 0x324c_5346];

/// A log or a checkpoint in the layout of another version of the file server: this one does not
/// touch it.
#[derive(Debug)]
pub struct OtherVersion;

impl std::fmt::Display for OtherVersion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "the disk was written by another version of the file server, and only that one opens it"
        )
    }
}

impl std::error::Error for OtherVersion {}

/// What a commit did. A `Restore` record carries the whole restored table as its data.
/// `Snapshot` names the tree as it is at that record; `DropSnapshot` deletes a snapshot.
/// `RestoreAs` is a restore that first names the tree it replaces, in the same record, so the
/// two never come apart. New variants go at the end: older segments must still decode.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum Body {
    Ops(Vec<LogOp>),
    Restore,
    Snapshot { name: String },
    DropSnapshot { name: String },
    RestoreAs { name: String },
}

/// `run` names the time the disk was open when the record was written (`disk::Run`).
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Header {
    pub run: Ino,
    pub seq: u64,
    pub time_ns: i64,
    pub writer: Option<Writer>,
    pub body: Body,
}

/// The mount client behind a commit and the commit id it sent, so a resent commit is spotted.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Writer {
    pub client_id: String,
    pub id: u64,
}

/// One record found in a segment. `data_base` is where its data starts in the segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub header: Header,
    pub data_base: u64,
    pub data_len: u64,
}

/// Builds the prefix and header of a record whose data is `data` joined together. The caller
/// writes the returned bytes and then the data.
pub fn encode(header: &Header, data: &[&[u8]]) -> anyhow::Result<Vec<u8>> {
    let header = bincode::serialize(header)?;
    let data_len: usize = data.iter().map(|part| part.len()).sum();
    let mut crc = crc32fast::Hasher::new();
    crc.update(&header);
    for part in data {
        crc.update(part);
    }
    let mut out = Vec::with_capacity(PREFIX_BYTES + header.len());
    out.extend_from_slice(&MAGIC.to_le_bytes());
    out.extend_from_slice(&u32::try_from(header.len())?.to_le_bytes());
    out.extend_from_slice(&(data_len as u64).to_le_bytes());
    out.extend_from_slice(&crc.finalize().to_le_bytes());
    out.extend_from_slice(&header);

    Ok(out)
}

/// Fails for a segment that another version of the file server wrote in a layout of its own.
pub fn check_layout(bytes: &[u8]) -> Result<(), OtherVersion> {
    match bytes.first_chunk().map(|first| u32::from_le_bytes(*first)) {
        Some(magic) if OLD_MAGIC.contains(&magic) => Err(OtherVersion),
        _ => Ok(()),
    }
}

/// The header of the first record of a segment. None when that one is torn or damaged.
pub fn first_header(bytes: &[u8]) -> Option<Header> {
    parse_one(bytes, 0).map(|record| record.header)
}

/// Reads records from the start of a segment. Stops at the first torn or damaged record and
/// returns how many bytes were good.
pub fn parse(bytes: &[u8]) -> (Vec<Record>, usize) {
    let mut records = Vec::new();
    let mut at = 0;
    while let Some(record) = parse_one(bytes, at) {
        at = (record.data_base + record.data_len) as usize;
        records.push(record);
    }

    (records, at)
}

fn parse_one(bytes: &[u8], at: usize) -> Option<Record> {
    let prefix = bytes.get(at..at.checked_add(PREFIX_BYTES)?)?;
    if u32::from_le_bytes(prefix[0..4].try_into().ok()?) != MAGIC {
        return None;
    }
    let header_len = u32::from_le_bytes(prefix[4..8].try_into().ok()?) as usize;
    let data_len = usize::try_from(u64::from_le_bytes(prefix[8..16].try_into().ok()?)).ok()?;
    let crc = u32::from_le_bytes(prefix[16..20].try_into().ok()?);
    let data_base = at + PREFIX_BYTES + header_len;
    let body = bytes.get(at + PREFIX_BYTES..data_base.checked_add(data_len)?)?;
    if crc32fast::hash(body) != crc {
        return None;
    }

    Some(Record {
        header: bincode::deserialize(&body[..header_len]).ok()?,
        data_base: data_base as u64,
        data_len: data_len as u64,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Only a layout that there was is another version. A log that a crash cut short or a disk damaged is
    /// one of ours.
    #[test]
    fn l1_a_damaged_log_is_not_another_version() {
        for ours in [&b""[..], b"FSL", b"FSL3", b"FSLx", b"\0\0\0\0"] {
            assert!(check_layout(ours).is_ok(), "{ours:?}");
        }
        for theirs in [b"FSL1", b"FSL2"] {
            assert!(check_layout(theirs).is_err());
        }
    }

    fn record(seq: u64, data: &[u8]) -> Vec<u8> {
        let header = Header {
            run: 2,
            seq: seq,
            time_ns: 1,
            writer: None,
            body: Body::Ops(vec![LogOp::Write {
                ino: 2,
                offset: 0,
                data_offset: 0,
                len: data.len() as u64,
            }]),
        };
        let mut bytes = encode(&header, &[data]).unwrap();
        bytes.extend_from_slice(data);

        bytes
    }

    #[test]
    fn parse_returns_records_and_data_positions() {
        let mut bytes = record(1, b"hello");
        let first_len = bytes.len();
        bytes.extend(record(2, b"world!"));

        let (records, good) = parse(&bytes);
        assert_eq!(good, bytes.len());
        assert_eq!(records.len(), 2);
        assert_eq!(records[0].header.seq, 1);
        assert_eq!(&bytes[records[0].data_base as usize..first_len], b"hello");
        assert_eq!(&bytes[records[1].data_base as usize..], b"world!");
    }

    #[test]
    fn parse_stops_at_a_torn_or_flipped_record() {
        let mut bytes = record(1, b"hello");
        let first_len = bytes.len();
        bytes.extend(record(2, b"world!"));

        let (records, good) = parse(&bytes[..bytes.len() - 1]);
        assert_eq!((records.len(), good), (1, first_len));
        let last = bytes.len() - 1;
        bytes[last] ^= 1;
        assert_eq!(parse(&bytes).1, first_len);
        assert_eq!(parse(&[0xff; 64]).1, 0);
    }
}
