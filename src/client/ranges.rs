//! A set of byte ranges of one file, used for "present in the cache" and "not shipped yet".

/// Sorted, disjoint, non-touching half-open ranges `(start, end)`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ranges(Vec<(u64, u64)>);

impl Ranges {
    pub fn clear(&mut self) {
        self.0.clear();
    }

    /// True when every byte of `start..end` is in the set. An empty range is always contained.
    pub fn contains(&self, start: u64, end: u64) -> bool {
        self.first_gap(start, end).is_none()
    }

    /// The end of the last range, 0 for an empty set.
    pub fn end(&self) -> u64 {
        self.0.last().map_or(0, |range| range.1)
    }

    /// The first byte of `start..end` that is not in the set.
    pub fn first_gap(&self, start: u64, end: u64) -> Option<u64> {
        if start >= end {
            return None;
        }
        let index = self.0.partition_point(|range| range.1 <= start);
        match self.0.get(index) {
            Some(range) if range.0 <= start => (range.1 < end).then_some(range.1),
            _ => Some(start),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The run of missing bytes around `at`, kept inside `0..limit`. `at` must be missing.
    pub fn gap_around(&self, at: u64, limit: u64) -> (u64, u64) {
        let index = self.0.partition_point(|range| range.1 <= at);
        let start = if index == 0 { 0 } else { self.0[index - 1].1 };
        let end = self.0.get(index).map_or(limit, |range| range.0.min(limit));

        (start, end)
    }

    /// The parts of `start..end` that are not in the set.
    pub fn gaps(&self, start: u64, end: u64) -> Vec<(u64, u64)> {
        let mut gaps = Vec::new();
        let mut cursor = start;
        while let Some(gap_start) = self.first_gap(cursor, end) {
            let gap_end = self.gap_around(gap_start, end).1;
            gaps.push((gap_start, gap_end));
            cursor = gap_end;
        }

        gaps
    }

    /// Adds `start..end` and returns how many bytes were not in the set before.
    pub fn insert(&mut self, start: u64, end: u64) -> u64 {
        if start >= end {
            return 0;
        }
        let first = self.0.partition_point(|range| range.1 < start);
        let mut merged = (start, end);
        let mut covered = 0;
        let mut last = first;
        while let Some(range) = self.0.get(last).filter(|range| range.0 <= end) {
            covered += range.1.min(end).saturating_sub(range.0.max(start));
            merged = (merged.0.min(range.0), merged.1.max(range.1));
            last += 1;
        }
        self.0.splice(first..last, [merged]);

        end - start - covered
    }

    /// Takes `start..end` out of the set.
    pub fn remove(&mut self, start: u64, end: u64) {
        let mut kept = Vec::with_capacity(self.0.len() + 1);
        for range in self.0.drain(..) {
            if range.0 < start.min(range.1) {
                kept.push((range.0, start.min(range.1)));
            }
            if end.max(range.0) < range.1 {
                kept.push((end.max(range.0), range.1));
            }
        }
        self.0 = kept;
    }

    /// Empties the set and returns what was in it.
    pub fn take(&mut self) -> Vec<(u64, u64)> {
        std::mem::take(&mut self.0)
    }

    /// The ranges in order.
    pub fn spans(&self) -> &[(u64, u64)] {
        &self.0
    }

    pub fn total(&self) -> u64 {
        self.0.iter().map(|range| range.1 - range.0).sum()
    }

    /// Drops everything at or after `size` and returns how many bytes were dropped.
    pub fn truncate(&mut self, size: u64) -> u64 {
        let before = self.total();
        self.0.retain_mut(|range| {
            range.1 = range.1.min(size);
            range.0 < range.1
        });

        before - self.total()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn insert_merges_and_counts_new_bytes() {
        let mut ranges = Ranges::default();
        assert_eq!(ranges.insert(10, 20), 10);
        assert_eq!(ranges.insert(30, 40), 10);
        assert_eq!(ranges.insert(20, 30), 10);
        assert_eq!(ranges.0, vec![(10, 40)]);
        assert_eq!(ranges.insert(0, 50), 20);
        assert_eq!(ranges.insert(5, 15), 0);
        assert_eq!(ranges.0, vec![(0, 50)]);
        assert_eq!(ranges.insert(60, 70), 10);
        assert_eq!(ranges.insert(45, 65), 10);
        assert_eq!(ranges.0, vec![(0, 70)]);
    }

    #[test]
    fn gaps_and_truncate() {
        let mut ranges = Ranges::default();
        ranges.insert(10, 20);
        ranges.insert(30, 40);
        assert!(ranges.contains(12, 18));
        assert!(!ranges.contains(12, 31));
        assert_eq!(ranges.first_gap(0, 15), Some(0));
        assert_eq!(ranges.first_gap(10, 35), Some(20));
        assert_eq!(ranges.first_gap(40, 41), Some(40));
        assert_eq!(ranges.gap_around(25, 100), (20, 30));
        assert_eq!(ranges.gap_around(50, 100), (40, 100));
        assert_eq!(ranges.gaps(0, 50), vec![(0, 10), (20, 30), (40, 50)]);
        assert_eq!(ranges.end(), 40);
        let mut cut = ranges.clone();
        cut.remove(15, 32);
        assert_eq!(cut.0, vec![(10, 15), (32, 40)]);
        cut.remove(0, 12);
        cut.remove(33, 34);
        assert_eq!(cut.0, vec![(12, 15), (32, 33), (34, 40)]);
        cut.remove(0, 100);
        assert_eq!(cut.end(), 0);
        assert_eq!(ranges.truncate(35), 5);
        assert_eq!(ranges.total(), 15);
        assert_eq!(ranges.truncate(5), 15);
        assert_eq!(ranges.take(), vec![]);
    }
}
