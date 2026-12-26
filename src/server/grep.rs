//! Server-side grep over one disk, for `POST /v1/disks/{id}/grep`. It takes the request of
//! Archil's `disk.grep` and runs next to the data, a few files at a time, with ripgrep's regex
//! syntax, glob rules and file types.

use super::disk::Disk;
use super::table::{Body, Refusal, Table};
use crate::proto::Ino;
use futures_util::StreamExt;
use globset::{GlobBuilder, GlobMatcher};
use ignore::types::{Types, TypesBuilder};
use regex::bytes::{Regex, RegexBuilder};
use serde::{Deserialize, Serialize};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

/// A file with a NUL byte in its first this many bytes is binary and not searched, as ripgrep.
const BINARY_PROBE: usize = 8 << 10;
const CHUNK_BYTES: u64 = 4 << 20;
const DEFAULT_RESULTS: usize = 1000;
/// Files searched at once at most, whatever `concurrency` asks: they share this server.
const MAX_CONCURRENCY: usize = 16;
const MAX_CONTEXT: u32 = 10;
const MAX_DURATION_SECONDS: u64 = 30;
const MAX_FILTERS: usize = 32;
/// A line without a newline in this many bytes is searched as it is.
const MAX_LINE_CARRY: usize = 16 << 20;
const MAX_LINE_BYTES: usize = 512 << 10;
/// A multiline search holds a whole file: bigger files are skipped.
const MAX_MULTILINE_FILE: u64 = 32 << 20;
const MAX_REQUESTED_CONCURRENCY: usize = 100;
const MAX_RESULTS: usize = 10_000;
const MAX_TEXT_BYTES: usize = 32 << 20;

/// The body of a grep. `directory` is a path on the disk, "" or "/" for the root; only files
/// right inside it are searched unless `recursive`. `globs` follow ripgrep's `-g` (a leading
/// `!` excludes, the last match wins), `types` and `types_not` its `-t` and `-T`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GrepRequest {
    pub directory: String,
    pub pattern: String,
    #[serde(default)]
    pub recursive: bool,
    pub max_duration_seconds: Option<u64>,
    pub concurrency: Option<usize>,
    pub max_results: Option<usize>,
    #[serde(default)]
    pub ignore_case: bool,
    #[serde(default)]
    pub multiline: bool,
    #[serde(default)]
    pub globs: Vec<String>,
    #[serde(default)]
    pub types: Vec<String>,
    #[serde(default)]
    pub types_not: Vec<String>,
    #[serde(default)]
    pub context_before: u32,
    #[serde(default)]
    pub context_after: u32,
}

/// What a grep found. `groups` holds the context lines around matches, when asked for.
/// `files_skipped` counts binary files, files that could not be read and, for a multiline
/// search, files too big to hold.
#[derive(Serialize)]
pub struct GrepAnswer {
    pub matches: Vec<Found>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub groups: Vec<Group>,
    pub stopped_reason: Stopped,
    pub files_scanned: u64,
    pub files_skipped: u64,
    pub duration_ms: u64,
    pub listing_ms: u64,
    pub grep_ms: u64,
}

/// One match: the line it starts on, counted from 1, and in a multiline search the line it ends
/// on. `text` is the whole of those lines, each cut at 512 KiB.
#[derive(Clone, Serialize)]
pub struct Found {
    pub path: String,
    pub line: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub end_line: Option<u64>,
    pub text: String,
}

/// Consecutive lines of one file around one or more matches.
#[derive(Serialize)]
pub struct Group {
    pub path: String,
    pub lines: Vec<Line>,
}

#[derive(Serialize)]
pub struct Line {
    pub line: u64,
    pub text: String,
    #[serde(rename = "match")]
    pub matched: bool,
}

/// Why a grep ended: it searched everything, found `max_results`, ran out of time, or produced
/// more text than an answer holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Stopped {
    Completed,
    MaxResults,
    Deadline,
    Incomplete,
}

/// The context lines kept while one file is read line by line.
struct Context {
    after: u32,
    after_left: u32,
    before: u32,
    group: Vec<Line>,
    groups: Vec<Vec<Line>>,
    recent: VecDeque<Line>,
}

/// Which files a grep reads, by path relative to its directory.
struct Filter {
    globs: Vec<(GlobMatcher, bool, bool)>,
    includes: bool,
    types: Option<Types>,
    types_not: Option<Types>,
}

/// A file a listing picked.
struct Listed {
    ino: Ino,
    path: String,
    size: u64,
}

/// What every file search adds to, and the shared reasons to stop.
struct Progress {
    deadline: Instant,
    found: AtomicUsize,
    groups: Mutex<Vec<Group>>,
    matches: Mutex<Vec<Found>>,
    max_results: usize,
    scanned: AtomicUsize,
    skipped: AtomicUsize,
    stop: Mutex<Option<Stopped>>,
    stopping: AtomicBool,
    text: AtomicUsize,
}

/// A checked request.
struct Search {
    context: (u32, u32),
    multiline: bool,
    regex: Regex,
}

/// Searches the files under directory `dir` of `table`, a view of `disk`, as `request` asks.
pub async fn run(
    disk: &Disk,
    table: &Table,
    dir: Ino,
    request: GrepRequest,
) -> Result<GrepAnswer, Refusal> {
    let started = Instant::now();
    let seconds = checked(
        request.max_duration_seconds,
        1,
        MAX_DURATION_SECONDS,
        "max_duration_seconds",
    )?;
    let concurrency = checked(
        request.concurrency.map(|n| n as u64),
        1,
        MAX_REQUESTED_CONCURRENCY as u64,
        "concurrency",
    )?;
    let max_results = checked(
        request.max_results.map(|n| n as u64),
        1,
        MAX_RESULTS as u64,
        "max_results",
    )?;
    let max_results = request
        .max_results
        .map_or(DEFAULT_RESULTS, |_| max_results as usize);
    for (context, name) in [
        (request.context_before, "context_before"),
        (request.context_after, "context_after"),
    ] {
        checked(Some(context as u64), 0, MAX_CONTEXT as u64, name)?;
    }
    let search = Search {
        context: (request.context_before, request.context_after),
        multiline: request.multiline,
        regex: regex(&request.pattern, request.ignore_case, request.multiline)?,
    };
    let filter = Filter::new(&request.globs, &request.types, &request.types_not)?;
    table.dir(dir)?;
    let files = tokio::task::block_in_place(|| list(table, dir, request.recursive, &filter));
    let listing_ms = started.elapsed().as_millis() as u64;
    let progress = Progress {
        deadline: started + Duration::from_secs(seconds),
        found: AtomicUsize::new(0),
        groups: Mutex::new(Vec::new()),
        matches: Mutex::new(Vec::new()),
        max_results: max_results,
        scanned: AtomicUsize::new(0),
        skipped: AtomicUsize::new(0),
        stop: Mutex::new(None),
        stopping: AtomicBool::new(false),
        text: AtomicUsize::new(0),
    };
    let grep_started = Instant::now();
    let searches = files
        .into_iter()
        .map(|file| search.file(disk, file, &progress));
    let at_once = (concurrency as usize).min(MAX_CONCURRENCY);
    futures_util::stream::iter(searches)
        .buffer_unordered(at_once)
        .collect::<Vec<()>>()
        .await;
    let mut matches = progress
        .matches
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner);
    matches.sort_by(|a, b| (&a.path, a.line).cmp(&(&b.path, b.line)));
    matches.truncate(max_results);
    let mut groups = progress
        .groups
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner);
    groups.sort_by(|a, b| (&a.path, a.lines[0].line).cmp(&(&b.path, b.lines[0].line)));
    let stopped = progress
        .stop
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner);

    Ok(GrepAnswer {
        matches: matches,
        groups: groups,
        stopped_reason: stopped.unwrap_or(Stopped::Completed),
        files_scanned: progress.scanned.load(Ordering::Relaxed) as u64,
        files_skipped: progress.skipped.load(Ordering::Relaxed) as u64,
        duration_ms: started.elapsed().as_millis() as u64,
        listing_ms: listing_ms,
        grep_ms: grep_started.elapsed().as_millis() as u64,
    })
}

impl Context {
    fn new(before: u32, after: u32) -> Context {
        Context {
            after: after,
            after_left: 0,
            before: before,
            group: Vec::new(),
            groups: Vec::new(),
            recent: VecDeque::new(),
        }
    }

    /// Takes the next line of the file. Matches open or extend a group with the lines before
    /// them; the lines after a match join it.
    fn feed(&mut self, number: u64, line: &[u8], matched: bool) {
        if self.before == 0 && self.after == 0 {
            return;
        }
        let line = Line {
            line: number,
            text: text(line),
            matched: matched,
        };
        if matched {
            let first = self.recent.front().map_or(number, |line| line.line);
            if self.group.last().is_some_and(|last| last.line + 1 < first) {
                self.groups.push(std::mem::take(&mut self.group));
            }
            self.group.extend(self.recent.drain(..));
            self.group.push(line);
            self.after_left = self.after;
        } else if self.after_left > 0 {
            self.group.push(line);
            self.after_left -= 1;
        } else {
            self.recent.push_back(line);
            if self.recent.len() > self.before as usize {
                self.recent.pop_front();
            }
        }
    }

    /// The groups of the file, once it is read.
    fn finish(mut self) -> Vec<Vec<Line>> {
        if !self.group.is_empty() {
            self.groups.push(self.group);
        }

        self.groups
    }
}

impl Filter {
    fn new(globs: &[String], types: &[String], types_not: &[String]) -> Result<Filter, Refusal> {
        if globs.len() > MAX_FILTERS || types.len() > MAX_FILTERS || types_not.len() > MAX_FILTERS {
            return Err(Refusal::new(
                libc::EINVAL,
                "at most 32 globs, types and types_not each",
            ));
        }
        let mut matchers = Vec::with_capacity(globs.len());
        for glob in globs {
            let (include, pattern) = match glob.strip_prefix('!') {
                Some(pattern) => (false, pattern),
                None => (true, glob.as_str()),
            };
            let matcher = GlobBuilder::new(pattern)
                .literal_separator(true)
                .build()
                .map_err(|error| Refusal::new(libc::EINVAL, &format!("bad glob: {error}")))?
                .compile_matcher();
            matchers.push((matcher, include, pattern.contains('/')));
        }

        Ok(Filter {
            includes: matchers.iter().any(|(_, include, _)| *include),
            globs: matchers,
            types: file_types(types)?,
            types_not: file_types(types_not)?,
        })
    }

    /// True for a file the grep reads. The last glob that matches decides; with include globs
    /// a file no glob matches is left out. Only then do types count, `types_not` first.
    fn keeps(&self, relative: &str, name: &str) -> bool {
        let decided = self
            .globs
            .iter()
            .rev()
            .find(|(matcher, _, slash)| matcher.is_match(if *slash { relative } else { name }));
        match decided {
            Some((_, include, _)) => *include,
            None if self.includes => false,
            None => {
                let typed = |types: &Option<Types>| {
                    types
                        .as_ref()
                        .map(|types| types.matched(name, false).is_whitelist())
                };
                typed(&self.types_not) != Some(true) && typed(&self.types) != Some(false)
            }
        }
    }
}

impl Progress {
    /// Takes the matches and groups of one file. False once the grep should stop.
    fn add(&self, path: &str, found: Vec<Found>, groups: Vec<Vec<Line>>) -> bool {
        let bytes: usize = found.iter().map(|found| found.text.len()).sum::<usize>()
            + groups
                .iter()
                .flatten()
                .map(|line| line.text.len())
                .sum::<usize>();
        if self.text.fetch_add(bytes, Ordering::Relaxed) + bytes > MAX_TEXT_BYTES {
            self.stop(Stopped::Incomplete);
            return false;
        }
        let count = found.len();
        lock(&self.matches).extend(found);
        let groups = groups.into_iter().map(|lines| Group {
            path: path.to_string(),
            lines: lines,
        });
        lock(&self.groups).extend(groups);
        if self.found.fetch_add(count, Ordering::Relaxed) + count >= self.max_results {
            self.stop(Stopped::MaxResults);
            return false;
        }

        true
    }

    /// False once the grep should stop, and stops it at the deadline.
    fn going(&self) -> bool {
        if self.stopping.load(Ordering::Relaxed) {
            return false;
        }
        if Instant::now() >= self.deadline {
            self.stop(Stopped::Deadline);
            return false;
        }

        true
    }

    fn stop(&self, why: Stopped) {
        lock(&self.stop).get_or_insert(why);
        self.stopping.store(true, Ordering::Relaxed);
    }
}

impl Search {
    /// Searches one file and adds what it found to `progress`. A file that cannot be read is
    /// skipped and makes the answer `incomplete`.
    async fn file(&self, disk: &Disk, file: Listed, progress: &Progress) {
        if !progress.going() {
            return;
        }
        progress.scanned.fetch_add(1, Ordering::Relaxed);
        if super::fault("slow-grep") {
            tokio::time::sleep(Duration::from_secs(2)).await;
        }
        let found = match self.multiline {
            true => self.whole_file(disk, &file, progress).await,
            false => self.by_lines(disk, &file, progress).await,
        };
        match found {
            Ok(Some((found, groups))) => {
                progress.add(&file.path, found, groups);
            }
            Ok(None) => {}
            Err(refusal) => {
                eprintln!(
                    "file-system: grep could not read {}: {}",
                    file.path, refusal.message
                );
                progress.skipped.fetch_add(1, Ordering::Relaxed);
                lock(&progress.stop).get_or_insert(Stopped::Incomplete);
            }
        }
    }

    /// Line mode: reads the file a chunk at a time and matches each line on its own. None for
    /// a binary file or one cut short by the deadline.
    async fn by_lines(
        &self,
        disk: &Disk,
        file: &Listed,
        progress: &Progress,
    ) -> Result<Option<(Vec<Found>, Vec<Vec<Line>>)>, Refusal> {
        let mut context = Context::new(self.context.0, self.context.1);
        let mut found = Vec::new();
        let mut carry: Vec<u8> = Vec::new();
        let (mut offset, mut number) = (0, 0);
        while offset < file.size {
            if !progress.going() {
                return Ok(None);
            }
            let chunk = disk.read(file.ino, offset, CHUNK_BYTES).await?;
            if chunk.is_empty() {
                break;
            }
            if offset == 0 && binary(&chunk) {
                progress.skipped.fetch_add(1, Ordering::Relaxed);
                return Ok(None);
            }
            offset += chunk.len() as u64;
            carry.extend_from_slice(&chunk);
            let end = match carry.iter().rposition(|byte| *byte == b'\n') {
                Some(at) => at + 1,
                None if carry.len() >= MAX_LINE_CARRY => carry.len(),
                None => continue,
            };
            for line in carry[..end].split_inclusive(|byte| *byte == b'\n') {
                number += 1;
                self.line(
                    file,
                    number,
                    line.strip_suffix(b"\n").unwrap_or(line),
                    &mut found,
                    &mut context,
                );
            }
            carry.drain(..end);
        }
        if !carry.is_empty() {
            number += 1;
            self.line(file, number, &carry, &mut found, &mut context);
        }

        Ok(Some((found, context.finish())))
    }

    fn line(
        &self,
        file: &Listed,
        number: u64,
        line: &[u8],
        found: &mut Vec<Found>,
        context: &mut Context,
    ) {
        let matched = self.regex.is_match(line);
        if matched {
            found.push(Found {
                path: file.path.clone(),
                line: number,
                end_line: None,
                text: text(line),
            });
        }
        context.feed(number, line, matched);
    }

    /// Multiline mode: matches the whole file at once; matches on the same or adjacent lines
    /// merge into one. None for a binary file, one too big to hold, or one cut short.
    async fn whole_file(
        &self,
        disk: &Disk,
        file: &Listed,
        progress: &Progress,
    ) -> Result<Option<(Vec<Found>, Vec<Vec<Line>>)>, Refusal> {
        if file.size > MAX_MULTILINE_FILE {
            progress.skipped.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        }
        let mut bytes = Vec::with_capacity(file.size as usize);
        while (bytes.len() as u64) < file.size {
            if !progress.going() {
                return Ok(None);
            }
            let chunk = disk.read(file.ino, bytes.len() as u64, CHUNK_BYTES).await?;
            if chunk.is_empty() {
                break;
            }
            bytes.extend_from_slice(&chunk);
        }
        if binary(&bytes) {
            progress.skipped.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        }
        let starts: Vec<usize> = std::iter::once(0)
            .chain(
                bytes
                    .iter()
                    .enumerate()
                    .filter(|(_, byte)| **byte == b'\n')
                    .map(|(at, _)| at + 1),
            )
            .filter(|start| *start < bytes.len())
            .collect();
        let line_of = |at: usize| starts.partition_point(|start| *start <= at) as u64;
        let mut spans: Vec<(u64, u64)> = Vec::new();
        for found in self.regex.find_iter(&bytes) {
            let first = line_of(found.start());
            let last = line_of(found.end().saturating_sub(1).max(found.start()));
            match spans.last_mut() {
                Some((_, end)) if first <= *end + 1 => *end = (*end).max(last),
                _ => spans.push((first, last)),
            }
        }
        let line_bytes = |number: u64| {
            let start = starts[number as usize - 1];
            let end = starts
                .get(number as usize)
                .map_or(bytes.len(), |next| next - 1);
            &bytes[start..end]
        };
        let found = spans
            .iter()
            .map(|(first, last)| Found {
                path: file.path.clone(),
                line: *first,
                end_line: Some(*last),
                text: (*first..=*last)
                    .map(|number| text(line_bytes(number)))
                    .collect::<Vec<_>>()
                    .join("\n"),
            })
            .collect();
        let mut context = Context::new(self.context.0, self.context.1);
        if self.context != (0, 0) {
            let mut spans = spans.iter().peekable();
            for number in 1..=starts.len() as u64 {
                while spans.next_if(|(_, last)| *last < number).is_some() {}
                let matched = spans.peek().is_some_and(|(first, _)| *first <= number);
                context.feed(number, line_bytes(number), matched);
            }
        }

        Ok(Some((found, context.finish())))
    }
}

/// True for bytes with a NUL near the start.
fn binary(bytes: &[u8]) -> bool {
    bytes[..bytes.len().min(BINARY_PROBE)].contains(&0)
}

/// `value` when it lies in `low..=high`, `high` when it is missing, else a refusal naming it.
fn checked(value: Option<u64>, low: u64, high: u64, name: &str) -> Result<u64, Refusal> {
    match value {
        None => Ok(high),
        Some(value) if (low..=high).contains(&value) => Ok(value),
        Some(_) => Err(Refusal::new(
            libc::EINVAL,
            &format!("{name} must be {low} to {high}"),
        )),
    }
}

/// Ripgrep's file types named in `names`, None for none.
fn file_types(names: &[String]) -> Result<Option<Types>, Refusal> {
    if names.is_empty() {
        return Ok(None);
    }
    let mut builder = TypesBuilder::new();
    builder.add_defaults();
    for name in names {
        builder.select(name);
    }
    let types = builder
        .build()
        .map_err(|error| Refusal::new(libc::EINVAL, &format!("bad file type: {error}")))?;

    Ok(Some(types))
}

/// The files the grep reads, breadth first, each with its path on the disk. Symlinks are not
/// followed.
fn list(table: &Table, dir: Ino, recursive: bool, filter: &Filter) -> Vec<Listed> {
    let base = table.dir_path(dir).unwrap_or_default();
    let base = base.trim_end_matches('/').to_string();
    let mut files = Vec::new();
    let mut queue = VecDeque::from([(dir, String::new())]);
    while let Some((at, relative)) = queue.pop_front() {
        let Ok(entries) = table.dir(at) else {
            continue;
        };
        for (name, child) in entries {
            let name = String::from_utf8_lossy(name);
            let path = match relative.is_empty() {
                true => name.to_string(),
                false => format!("{relative}/{name}"),
            };
            match table.inodes.get(child).map(|inode| &inode.body) {
                Some(Body::Dir { .. }) if recursive => queue.push_back((*child, path)),
                Some(Body::File { size, .. }) if filter.keeps(&path, &name) => {
                    files.push(Listed {
                        ino: *child,
                        path: format!("{base}/{path}"),
                        size: *size,
                    });
                }
                _ => {}
            }
        }
    }

    files
}

fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The regex of `pattern` in ripgrep's syntax. Outside multiline mode each line of the pattern
/// is an alternative. `^` and `$` match at every line.
fn regex(pattern: &str, ignore_case: bool, multiline: bool) -> Result<Regex, Refusal> {
    if pattern.is_empty() {
        return Err(Refusal::new(libc::EINVAL, "pattern is empty"));
    }
    let pattern = match multiline || !pattern.contains('\n') {
        true => pattern.to_string(),
        false => {
            let alternatives = pattern.split('\n').map(|part| format!("(?:{part})"));
            alternatives.collect::<Vec<_>>().join("|")
        }
    };

    RegexBuilder::new(&pattern)
        .case_insensitive(ignore_case)
        .multi_line(true)
        .build()
        .map_err(|error| Refusal::new(libc::EINVAL, &format!("bad pattern: {error}")))
}

/// A line as text, cut at `MAX_LINE_BYTES`.
fn text(line: &[u8]) -> String {
    String::from_utf8_lossy(&line[..line.len().min(MAX_LINE_BYTES)]).into_owned()
}
