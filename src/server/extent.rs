//! Where the bytes of one file live: a map from file offset to a run of bytes in a segment object.

use imbl::OrdMap;
use serde::{Deserialize, Serialize};

/// The `disk` of an extent whose bytes are in a plain disk's bucket, in the object the file's
/// `source` names, at `off` equal to the file offset.
pub const BUCKET: u32 = u32::MAX;

/// A run of bytes inside one segment object. `disk` indexes the table's disk list, so a branch
/// can point at segments its parent owns.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Extent {
    pub disk: u32,
    pub obj: u64,
    pub off: u64,
    pub len: u64,
}

/// File content as non-overlapping extents keyed by file offset. Gaps are holes and read as zeros.
#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq, Serialize)]
pub struct ExtentMap {
    map: OrdMap<u64, Extent>,
}

/// Part of a read: `extent` holds the bytes for file offset `at`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Piece {
    pub at: u64,
    pub extent: Extent,
}

impl ExtentMap {
    /// Every extent of the file, in offset order.
    pub fn extents(&self) -> impl Iterator<Item = &Extent> {
        self.map.values()
    }

    /// Returns the extents that cover `[offset, offset + len)`, clipped to that range, in order.
    pub fn resolve(&self, offset: u64, len: u64) -> Vec<Piece> {
        let end = offset.saturating_add(len);

        self.overlapping(offset, end)
            .into_iter()
            .map(|(start, extent)| {
                let skip = offset.saturating_sub(start);
                let stop = end.min(start + extent.len);

                Piece {
                    at: start + skip,
                    extent: Extent {
                        disk: extent.disk,
                        obj: extent.obj,
                        off: extent.off + skip,
                        len: stop - start - skip,
                    },
                }
            })
            .collect()
    }

    /// Drops every byte at or after `size`.
    pub fn truncate(&mut self, size: u64) {
        self.cut(size, u64::MAX);
    }

    /// Lays `extent` over `[at, at + extent.len)`, splitting whatever was there.
    pub fn write(&mut self, at: u64, extent: Extent) {
        if extent.len == 0 {
            return;
        }
        self.cut(at, at + extent.len);
        self.map.insert(at, extent);
    }

    /// Removes `[from, to)`, keeping the parts of older extents that stick out on either side.
    fn cut(&mut self, from: u64, to: u64) {
        for (start, extent) in self.overlapping(from, to) {
            self.map.remove(&start);
            if start < from {
                self.map.insert(
                    start,
                    Extent {
                        len: from - start,
                        ..extent
                    },
                );
            }
            let end = start + extent.len;
            if end > to {
                let skip = to - start;
                self.map.insert(
                    to,
                    Extent {
                        off: extent.off + skip,
                        len: end - to,
                        ..extent
                    },
                );
            }
        }
    }

    /// Extents that share at least one byte with `[from, to)`.
    fn overlapping(&self, from: u64, to: u64) -> Vec<(u64, Extent)> {
        let before = self
            .map
            .get_prev(&from)
            .filter(|(start, extent)| **start < from && **start + extent.len > from)
            .map(|(start, extent)| (*start, *extent));

        before
            .into_iter()
            .chain(
                self.map
                    .range(from..to)
                    .map(|(start, extent)| (*start, *extent)),
            )
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extent(obj: u64, off: u64, len: u64) -> Extent {
        Extent {
            disk: 0,
            obj: obj,
            off: off,
            len: len,
        }
    }

    fn pieces(map: &ExtentMap, offset: u64, len: u64) -> Vec<(u64, u64, u64, u64)> {
        map.resolve(offset, len)
            .iter()
            .map(|piece| {
                (
                    piece.at,
                    piece.extent.obj,
                    piece.extent.off,
                    piece.extent.len,
                )
            })
            .collect()
    }

    #[test]
    fn holes_are_gaps_between_pieces() {
        let mut map = ExtentMap::default();
        map.write(100, extent(1, 0, 50));
        map.write(300, extent(2, 0, 50));

        assert_eq!(
            pieces(&map, 0, 1000),
            vec![(100, 1, 0, 50), (300, 2, 0, 50)]
        );
        assert_eq!(pieces(&map, 150, 150), vec![]);
        assert_eq!(
            pieces(&map, 120, 200),
            vec![(120, 1, 20, 30), (300, 2, 0, 20)]
        );
    }

    #[test]
    fn overlay_splits_an_older_extent_in_three() {
        let mut map = ExtentMap::default();
        map.write(0, extent(1, 1000, 100));
        map.write(40, extent(2, 0, 20));

        assert_eq!(
            pieces(&map, 0, 100),
            vec![(0, 1, 1000, 40), (40, 2, 0, 20), (60, 1, 1060, 40)]
        );
    }

    #[test]
    fn overlay_swallows_and_trims_neighbours() {
        let mut map = ExtentMap::default();
        map.write(0, extent(1, 0, 10));
        map.write(10, extent(2, 0, 10));
        map.write(20, extent(3, 0, 10));
        map.write(5, extent(4, 0, 20));

        assert_eq!(
            pieces(&map, 0, 30),
            vec![(0, 1, 0, 5), (5, 4, 0, 20), (25, 3, 5, 5)]
        );
    }

    #[test]
    fn rewrite_at_the_same_offset_replaces() {
        let mut map = ExtentMap::default();
        map.write(0, extent(1, 0, 10));
        map.write(0, extent(2, 0, 4));

        assert_eq!(pieces(&map, 0, 10), vec![(0, 2, 0, 4), (4, 1, 4, 6)]);
    }

    #[test]
    fn truncate_trims_and_drops() {
        let mut map = ExtentMap::default();
        map.write(0, extent(1, 0, 10));
        map.write(10, extent(2, 0, 10));
        map.write(30, extent(3, 0, 10));
        map.truncate(15);

        assert_eq!(pieces(&map, 0, 100), vec![(0, 1, 0, 10), (10, 2, 0, 5)]);
        map.truncate(0);
        assert_eq!(pieces(&map, 0, 100), vec![]);
    }

    #[test]
    fn zero_length_write_changes_nothing() {
        let mut map = ExtentMap::default();
        map.write(0, extent(1, 0, 10));
        map.write(5, extent(2, 0, 0));

        assert_eq!(pieces(&map, 0, 10), vec![(0, 1, 0, 10)]);
    }
}
