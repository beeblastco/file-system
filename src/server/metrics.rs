//! Prometheus text for `GET /metrics` on the admin port. Labels carry the disk id only.

use std::fmt::Write;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

/// Upper bounds of the fsync latency buckets, in seconds.
const FSYNC_BOUNDS: [f64; 10] = [
    0.0005, 0.001, 0.0025, 0.005, 0.01, 0.025, 0.05, 0.1, 0.25, 1.0,
];

/// One per-disk series: name, prometheus type, help text, and its value for a disk if any.
type Series = (
    &'static str,
    &'static str,
    &'static str,
    fn(&DiskSample) -> Option<u64>,
);

/// What one open disk counts while it is open.
#[derive(Default)]
pub struct DiskCounters {
    pub commits: AtomicU64,
    fsync_buckets: [AtomicU64; FSYNC_BOUNDS.len()],
    fsync_count: AtomicU64,
    fsync_micros: AtomicU64,
}

/// One open disk's numbers for a scrape.
pub struct DiskSample<'a> {
    pub id: &'a str,
    pub bytes: u64,
    pub inodes: u64,
    pub writers: u64,
    pub connections: u64,
    pub counters: &'a DiskCounters,
    /// Records in the log that the store does not have yet.
    pub upload_backlog_records: u64,
    /// For a plain disk, bytes its bucket does not have yet.
    pub plain_backlog_bytes: Option<u64>,
    /// For how long the store or bucket has taken nothing that waits for it.
    pub store_behind_secs: u64,
}

/// The server-wide numbers for a scrape.
pub struct ServerSample {
    pub connections: u64,
    pub open_disks: u64,
    pub receiving_bytes: u64,
    pub sending_bytes: u64,
    pub data_dir_free_bytes: u64,
}

impl DiskCounters {
    /// Counts one fsync of the log that took `took`.
    pub fn fsync(&self, took: Duration) {
        let seconds = took.as_secs_f64();
        if let Some(bucket) = FSYNC_BOUNDS.iter().position(|bound| seconds <= *bound) {
            self.fsync_buckets[bucket].fetch_add(1, Ordering::Relaxed);
        }
        self.fsync_count.fetch_add(1, Ordering::Relaxed);
        self.fsync_micros
            .fetch_add(took.as_micros() as u64, Ordering::Relaxed);
    }
}

/// The exposition text for the server and its open disks.
pub fn render(server: &ServerSample, disks: &[DiskSample]) -> String {
    let mut out = String::new();
    gauge(
        &mut out,
        "file_system_connections",
        "Mount connections open now.",
        server.connections,
    );
    gauge(
        &mut out,
        "file_system_open_disks",
        "Disks open in this server.",
        server.open_disks,
    );
    gauge(
        &mut out,
        "file_system_receiving_bytes",
        "Bytes of --max-receive-bytes that large requests have now.",
        server.receiving_bytes,
    );
    gauge(
        &mut out,
        "file_system_sending_bytes",
        "Bytes of --max-send-bytes that large answers have now.",
        server.sending_bytes,
    );
    gauge(
        &mut out,
        "file_system_data_dir_free_bytes",
        "Free space in the data dir.",
        server.data_dir_free_bytes,
    );
    let per_disk: [Series; 8] = [
        (
            "file_system_disk_bytes",
            "gauge",
            "Bytes of file data the disk holds.",
            |d| Some(d.bytes),
        ),
        (
            "file_system_disk_inodes",
            "gauge",
            "Inodes the disk holds.",
            |d| Some(d.inodes),
        ),
        (
            "file_system_disk_writers",
            "gauge",
            "Writable mounts of the disk.",
            |d| Some(d.writers),
        ),
        (
            "file_system_disk_connections",
            "gauge",
            "Mount connections to the disk.",
            |d| Some(d.connections),
        ),
        (
            "file_system_disk_commits_total",
            "counter",
            "Log records appended since the disk opened.",
            |d| Some(d.counters.commits.load(Ordering::Relaxed)),
        ),
        (
            "file_system_disk_upload_backlog_records",
            "gauge",
            "Log records not in the store yet.",
            |d| Some(d.upload_backlog_records),
        ),
        (
            "file_system_disk_plain_backlog_bytes",
            "gauge",
            "Bytes a plain disk's bucket does not have yet.",
            |d| d.plain_backlog_bytes,
        ),
        (
            "file_system_disk_store_behind_seconds",
            "gauge",
            "Seconds the store or bucket has taken nothing that waits for it, 0 when nothing waits.",
            |d| Some(d.store_behind_secs),
        ),
    ];
    for (name, kind, help, value) in per_disk {
        let _ = writeln!(out, "# HELP {name} {help}\n# TYPE {name} {kind}");
        for disk in disks {
            if let Some(value) = value(disk) {
                let _ = writeln!(out, "{name}{{disk=\"{}\"}} {value}", disk.id);
            }
        }
    }
    let name = "file_system_disk_fsync_seconds";
    let _ = writeln!(
        out,
        "# HELP {name} Latency of fsyncs of the disk's log.\n# TYPE {name} histogram"
    );
    for disk in disks {
        let counters = disk.counters;
        let mut below = 0;
        for (bound, bucket) in FSYNC_BOUNDS.iter().zip(&counters.fsync_buckets) {
            below += bucket.load(Ordering::Relaxed);
            let _ = writeln!(
                out,
                "{name}_bucket{{disk=\"{}\",le=\"{bound}\"}} {below}",
                disk.id
            );
        }
        let count = counters.fsync_count.load(Ordering::Relaxed);
        let seconds = counters.fsync_micros.load(Ordering::Relaxed) as f64 / 1e6;
        let _ = writeln!(
            out,
            "{name}_bucket{{disk=\"{}\",le=\"+Inf\"}} {count}",
            disk.id
        );
        let _ = writeln!(out, "{name}_sum{{disk=\"{}\"}} {seconds}", disk.id);
        let _ = writeln!(out, "{name}_count{{disk=\"{}\"}} {count}", disk.id);
    }

    out
}

fn gauge(out: &mut String, name: &str, help: &str, value: u64) {
    let _ = writeln!(
        out,
        "# HELP {name} {help}\n# TYPE {name} gauge\n{name} {value}"
    );
}
