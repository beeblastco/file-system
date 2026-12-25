//! Random programs on real mounts, against a model of what the programs were told, with a server that
//! goes away, is killed or loses power, a disk that fills up and mounts that are killed. Whatever was
//! answered ok is on the server or named as lost after it was made, no other file is harmed for it, and
//! a killed mount leaves the server where the mount stood at some moment. A call fails only where there
//! is a reason for it.
//!
//! A run of the suite takes `SEQUENCES` fixed seeds. For a long one, about 100 a minute on 4 cores:
//! `BYEOL_FIRST=1000 BYEOL_SEQUENCES=2000 BYEOL_WORKERS=20 cargo test --release --features faults
//! --test random_ops -- --nocapture`. `BYEOL_SEED=<seed>` runs one again, and with `BYEOL_HOLD` set a
//! sequence whose mount hangs stays as it is, to be looked at.
//! Needs /dev/fuse, curl, and fusermount3 when not run as root.

mod support;

use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::os::fd::IntoRawFd;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use support::Server;

/// Seeds that failed once.
const KNOWN: [u64; 15] = [
    80921, 90000, 90014, 90049, 90056, 90075, 90107, 90131, 110022, 120064, 120113, 130074, 140046,
    300553, 800678,
];
const SEQUENCES: u64 = 24;
const WORKERS: u64 = 8;
const ROUNDS: usize = 3;
/// How long a call may take while the server is away before the server comes back for it, and how long
/// it may take then.
const AWAY: Duration = Duration::from_millis(500);
const HANGS: Duration = Duration::from_secs(60);
/// Longer than the mount waits for the answer to a replace.
const LONG_AWAY: Duration = Duration::from_secs(33);
/// Of a hundred calls at least this many go through, so a mount that refuses everything passes no run.
const FLOOR: u64 = 85;
/// Below `both` are files in a folder that every mount writes, each its own. `t` and `u` come and go.
const NAMES: [&str; 12] = [
    "a", "b", "c", "tmp", "s/a", "s/b", "a", "b", "both/a", "both/b", "t/a", "t/b",
];

/// A small generator, the same everywhere.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);

        (mixed ^ (mixed >> 31)) % limit
    }

    fn one_in(&mut self, chances: u64) -> bool {
        self.below(chances) == 0
    }

    fn pick<'a, T>(&mut self, from: &'a [T]) -> &'a T {
        &from[self.below(from.len() as u64) as usize]
    }
}

/// Forwards TCP to the server until it is cut, and again once it is joined.
#[derive(Clone)]
struct Proxy {
    address: String,
    cut: Arc<AtomicBool>,
    streams: Arc<Mutex<Vec<TcpStream>>>,
}

impl Proxy {
    fn start(upstream: String) -> Proxy {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let proxy = Proxy {
            address: listener.local_addr().unwrap().to_string(),
            cut: Arc::default(),
            streams: Arc::default(),
        };
        let (cut, streams) = (Arc::clone(&proxy.cut), Arc::clone(&proxy.streams));
        std::thread::spawn(move || {
            for client in listener.incoming().flatten() {
                let mut open = streams.lock().unwrap();
                if cut.load(Ordering::SeqCst) {
                    continue;
                }
                let Ok(server) = TcpStream::connect(&upstream) else {
                    continue;
                };
                for (from, to) in [(&client, &server), (&server, &client)] {
                    from.set_nodelay(true).unwrap();
                    let (mut from, mut to) = (from.try_clone().unwrap(), to.try_clone().unwrap());
                    std::thread::spawn(move || {
                        let _ = std::io::copy(&mut from, &mut to);
                        let _ = (from.shutdown(Shutdown::Both), to.shutdown(Shutdown::Both));
                    });
                }
                open.extend([client, server]);
            }
        });

        proxy
    }

    fn cut(&self) {
        let mut open = self.streams.lock().unwrap();
        self.cut.store(true, Ordering::SeqCst);
        for stream in open.drain(..) {
            let _ = stream.shutdown(Shutdown::Both);
        }
    }

    fn join(&self) {
        self.cut.store(false, Ordering::SeqCst);
    }
}

type Id = u64;

/// A file as its programs know it.
#[derive(Clone, Debug, Default)]
struct Inode {
    bytes: Arc<Vec<u8>>,
    /// Every content it had this round, the first one from before it.
    versions: Vec<Arc<Vec<u8>>>,
    /// `loose` at some time this round.
    failed: bool,
    /// A call failed half-way: its bytes may be anything.
    loose: bool,
    /// It was there when the round began.
    old: bool,
    /// Its bytes changed since.
    changed: bool,
    /// Its permissions, once a program set them this round.
    mode: Option<u32>,
}

impl Inode {
    fn fail(&mut self) {
        self.loose = true;
        self.failed = true;
    }
}

/// What the programs of one mount were told, below its directory.
#[derive(Clone, Debug, Default)]
struct Model {
    /// Which of `t` and `u` there are.
    dirs: BTreeSet<String>,
    files: BTreeMap<String, Id>,
    inodes: HashMap<Id, Inode>,
    /// For a file replaced by a rename, the file that took its place.
    replaced: HashMap<Id, Id>,
    next: Id,
}

impl Model {
    fn change(&mut self, id: Id, change: impl FnOnce(&mut Vec<u8>)) {
        let inode = self.inodes.get_mut(&id).unwrap();
        change(Arc::make_mut(&mut inode.bytes));
        inode.changed = true;
        inode.versions.push(inode.bytes.clone());
    }

    fn make(&mut self, name: &str) -> Id {
        self.next += 1;
        let made = Inode {
            versions: vec![Arc::default()],
            ..Inode::default()
        };
        self.inodes.insert(self.next, made);
        self.files.insert(name.to_string(), self.next);

        self.next
    }

    fn of(&self, name: &str) -> Option<&Inode> {
        self.files.get(name).map(|id| &self.inodes[id])
    }

    fn has_name(&self, id: Id) -> bool {
        self.files.values().any(|named| *named == id)
    }
}

/// One mount with the model of its directory.
struct Bay<'a> {
    base: String,
    child: Option<Child>,
    dir: tempfile::TempDir,
    /// Open files, each with the inode it was opened on.
    handles: Vec<(Arc<File>, Id)>,
    /// It lost something since it was mounted.
    lossy: bool,
    model: Model,
    proxy: Proxy,
    server: &'a Server,
    /// Paths whose files were synced, with the bytes they had and when.
    synced: BTreeMap<String, (Arc<Vec<u8>>, u64)>,
    /// What each call left, for a mount that is killed.
    steps: Vec<Model>,
    /// Names used after a loss of their file was told, when the program could not know what they lead
    /// to, until it made the file anew.
    unsure: BTreeSet<String>,
    /// All that were, this round.
    blurred: BTreeSet<String>,
    /// When the latest change of each name began, in microseconds: a loss told before that is another.
    touched: BTreeMap<String, u64>,
    /// How long a call waits for a server that is away before that comes back.
    patience: Duration,
    /// The server is or was away this round, or the disk nearly full: why a call may fail, and how.
    away: bool,
    limited: bool,
    /// A call may fail or lose something this round.
    trouble: bool,
    wrong: Vec<String>,
    calls: (u64, u64),
    /// A call of this step did something, or may have: one that a read-only mount refused did not.
    acted: bool,
    writeback: bool,
    /// The connections of every mount of the sequence.
    proxies: Vec<Proxy>,
    log: Vec<String>,
    /// Where this round begins in `log`.
    since: usize,
}

/// The bytes of one write: which write it was can be told from any of them.
fn bytes(tag: u64, len: usize) -> Vec<u8> {
    let tag = tag.to_le_bytes();

    (0..len).map(|at| tag[at % 3] ^ (at / 4096) as u8).collect()
}

impl<'a> Bay<'a> {
    fn new(server: &'a Server, number: usize, writeback: bool) -> Bay<'a> {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("mnt")).unwrap();
        let state = dir.path().join(".mnt.byeol");
        fs::create_dir(&state).unwrap();
        fs::set_permissions(&state, std::os::unix::fs::PermissionsExt::from_mode(0o700)).unwrap();

        Bay {
            base: format!("m{number}"),
            child: None,
            dir: dir,
            handles: Vec::new(),
            lossy: false,
            model: Model::default(),
            proxy: Proxy::start(server.mounts.clone()),
            server: server,
            synced: BTreeMap::new(),
            steps: Vec::new(),
            unsure: BTreeSet::new(),
            blurred: BTreeSet::new(),
            touched: BTreeMap::new(),
            patience: AWAY,
            away: false,
            limited: false,
            trouble: false,
            wrong: Vec::new(),
            calls: (0, 0),
            acted: false,
            writeback: writeback,
            proxies: Vec::new(),
            log: Vec::new(),
            since: 0,
        }
    }

    fn at(&self, name: &str) -> PathBuf {
        self.dir.path().join("mnt").join(&self.path(name)[1..])
    }

    /// The path on the disk of what this mount calls `name`.
    fn path(&self, name: &str) -> String {
        match name.strip_prefix("both/") {
            Some(name) => format!("/both/{}-{name}", self.base),
            None => format!("/{}/{name}", self.base),
        }
    }

    /// True when a loss that was told at `since` or later is one of `name`, or of a folder it is in.
    fn told_since(&self, told: &[(u64, String)], name: &str, since: u64) -> bool {
        let path = self.path(name);
        let is_of = |word: &str| {
            let rest = path.strip_prefix(word.trim_end_matches([':', ',']));

            word.len() > 1 && rest.is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
        };
        let mut told = told.iter().filter(|(id, _)| *id >= since);

        told.any(|(_, text)| text.split_whitespace().any(is_of))
    }

    fn start(&mut self) {
        let log = OpenOptions::new()
            .create(true)
            .append(true)
            .open(self.dir.path().join("log"))
            .unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_byeol"));
        command.args(["mount", "--server", &self.proxy.address, "--cache-dir"]);
        command.arg(self.dir.path().join("cache"));
        command
            .arg("--state-dir")
            .arg(self.dir.path().join(".mnt.byeol"));
        if !self.writeback {
            command.arg("--no-writeback-cache");
        }
        let far = byeol::proto::unix_now() + 3600;
        command.arg(self.dir.path().join("mnt"));
        command.env("BYEOL_TOKEN", self.server.token_for(&self.base, far));
        self.child = Some(command.stderr(log).spawn().unwrap());
        let mounted = self.dir.path().join("mnt");
        let up = || {
            let mounts = fs::read_to_string("/proc/self/mounts").unwrap();
            mounts.contains(&format!(" {} ", mounted.display()))
        };
        let deadline = Instant::now() + Duration::from_secs(60);
        while !up() {
            assert!(
                Instant::now() < deadline,
                "it does not mount\n{}",
                self.story()
            );
            std::thread::sleep(Duration::from_millis(3));
        }
        let _ = fs::create_dir_all(self.at("s"));
        for dir in [self.at(""), self.at("s"), self.dir.path().join("mnt/both")] {
            assert!(fs::read_dir(dir).unwrap().count() < 1000);
        }
    }

    /// Ends the process at once.
    fn kill(&mut self) {
        if let Some(mut child) = self.child.take() {
            let _ = (child.kill(), child.wait());
        }
        self.handles.clear();
        for [program, flag] in [["fusermount3", "-uz"], ["umount", "-l"]] {
            let mut unmount = Command::new(program);
            let unmount = unmount.arg(flag).arg(self.dir.path().join("mnt"));
            let done = unmount.stderr(Stdio::null()).status();
            if done.is_ok_and(|status| status.success()) {
                break;
            }
        }
    }

    /// The losses told so far that nobody read, with when each was told.
    fn notices(&self) -> Vec<(u64, String)> {
        let folder = self.dir.path().join(".mnt.byeol");
        let mut told: Vec<(u64, String)> = fs::read_dir(folder)
            .unwrap()
            .flatten()
            .filter_map(|entry| {
                let name = entry.file_name().to_string_lossy().into_owned();
                let id = name.strip_prefix("lost-")?.parse().ok()?;

                Some((id, fs::read_to_string(entry.path()).ok()?))
            })
            .collect();
        told.sort();

        told
    }

    /// Makes a call of a program. While the server is away one that waits for it has it come back.
    fn call<T: Send + 'static>(
        &mut self,
        what: String,
        call: impl FnOnce() -> std::io::Result<T> + Send + 'static,
    ) -> std::io::Result<T> {
        let (done, answer) = std::sync::mpsc::channel();
        std::thread::spawn(move || done.send(call()));
        let mut answered = answer.recv_timeout(self.patience);
        let give_up = Instant::now() + HANGS;
        while answered.is_err() && Instant::now() < give_up {
            // More than once: the call may have the connection cut itself, however late it runs. And all
            // of them: a program that it starts inherits the open files of every mount, and closes them.
            self.proxies.iter().for_each(Proxy::join);
            answered = answer.recv_timeout(AWAY);
        }
        let answered = answered.unwrap_or_else(|_| {
            if std::env::var_os("BYEOL_HOLD").is_some() {
                println!(
                    "HELD {}: {what} hangs\n{}",
                    std::process::id(),
                    self.story()
                );
                std::thread::sleep(Duration::from_secs(86_400));
            }
            panic!("{what} hangs\n{}", self.story())
        });
        let error = answered.as_ref().err().map(|error| error.to_string());
        let code = answered.as_ref().err().map(std::io::Error::raw_os_error);
        self.acted |= code != Some(Some(libc::EROFS));
        self.calls.0 += 1;
        self.calls.1 += u64::from(error.is_none());
        if let (Some(error), Some(code)) = (&error, code)
            && !(self.trouble && self.explains(&what, code))
        {
            self.wrong
                .push(format!("{what} failed for no reason: {error}"));
        }
        self.log
            .push(format!("{what}: {}", error.as_deref().unwrap_or("ok")));

        answered
    }

    /// True when what happened to this mount so far is a reason for this errno, None of a `byeol` command.
    fn explains(&self, what: &str, code: Option<i32>) -> bool {
        let told = self.notices();
        match code {
            Some(libc::EDQUOT) => self.limited || self.lossy,
            Some(libc::EIO) => self.away || self.lossy || !told.is_empty(),
            // The notice may be on its way to the disk: `check` looks for it.
            Some(libc::EROFS) => true,
            // A name does not lead where the program thinks once a loss was told or an answer lost.
            Some(libc::ENOENT | libc::EEXIST | libc::ENOTEMPTY) => {
                let failed = self.model.inodes.values().any(|inode| inode.failed);

                failed || self.lossy || !told.is_empty() || !self.blurred.is_empty()
            }
            // The file was removed and is back, as that was refused: what was open on it is not.
            Some(libc::ESTALE) => what.starts_with("write handle") && !told.is_empty(),
            Some(_) => false,
            None => true,
        }
    }

    fn story(&self) -> String {
        let log = fs::read_to_string(self.dir.path().join("log")).unwrap_or_default();

        format!("{}:\n  {}\n{log}", self.base, self.log.join("\n  "))
    }

    /// One random call of a program, and what it means when it is answered ok.
    fn step(&mut self, random: &mut Random, tag: u64) {
        self.acted = false;
        let (name, other) = (self.pick(random), self.pick(random));
        for name in [&name, &other] {
            if let Some((dir @ ("t" | "u"), _)) = name.split_once('/')
                && !self.model.dirs.contains(dir)
            {
                let at = self.at(dir);
                let made = self.call(format!("make {dir}"), move || fs::create_dir(at));
                self.model.dirs.insert(dir.to_string());
                self.steps.push(self.model.clone());
                if made.is_err() {
                    self.blur([dir.to_string()]);
                    return;
                }
            }
        }
        let sizes = [0, 5, 700, 3_000, 60_000, 200_000];
        let len = match random.one_in(60) {
            true => 17 << 20,
            false => *random.pick(&sizes),
        };
        let (at, to) = (self.at(&name), self.at(&other));
        let mut there = self.model.files.get(&name).copied();
        let mut names = vec![name.clone()];
        let began = now();
        // What the program made anew here, so it knows again what the names lead to.
        let mut anew = Vec::new();
        let doubted = |bay: &Bay, name: &str| {
            let since = bay.touched.get(name).copied().unwrap_or(0);

            bay.unsure.contains(name) || bay.told_since(&bay.notices(), name, since)
        };
        let what = match (random.below(28), there, self.model.files.get(&other)) {
            (5..=16 | 20..=24, None, _) | (13 | 20 | 21 | 24, _, Some(_)) | (12, _, None) => 0,
            (17 | 18, ..) if self.handles.is_empty() => 16,
            (what, ..) => what,
        };
        match what {
            0..=2 => {
                let data = bytes(tag, len);
                let new = data.clone();
                let doubt = doubted(self, &name);
                if doubt {
                    there = None;
                    self.blur(self.alike(&name));
                    self.model.files.remove(&name);
                }
                let done = self.call(format!("write {name} {len}"), move || {
                    if doubt {
                        clear(&at)?;
                    }
                    write(&at, &data)
                });
                if done.is_ok() {
                    anew.push(name.clone());
                }
                let id = there.unwrap_or_else(|| match done {
                    Ok(()) => self.model.make(&name),
                    // Made or not: the file may be there, empty or cut short.
                    Err(_) => self.model.make(&name),
                });
                match done {
                    Ok(()) => {
                        self.model.change(id, |bytes| bytes.clear());
                        self.model.change(id, |bytes| *bytes = new);
                        self.model.inodes.get_mut(&id).unwrap().loose = false;
                    }
                    Err(_) => self.fail(&[&name]),
                }
            }
            3 | 4 => {
                // An atomic save.
                let data = bytes(tag, len);
                let new = data.clone();
                let tmp = self.at("tmp");
                names = vec!["tmp".to_string(), name.clone()];
                if name == "tmp" {
                    return;
                }
                let doubt = doubted(self, "tmp");
                if doubt {
                    self.blur(self.alike("tmp"));
                    self.model.files.remove("tmp");
                }
                let saved = self.call(format!("save {name} {len}"), move || {
                    if doubt {
                        clear(&tmp)?;
                    }
                    write(&tmp, &data)?;
                    fs::rename(&tmp, &at)
                });
                match saved {
                    Ok(()) => {
                        let id = match self.model.files.get("tmp") {
                            Some(id) => *id,
                            None => self.model.make("tmp"),
                        };
                        self.model.change(id, |bytes| bytes.clear());
                        self.model.change(id, |bytes| *bytes = new);
                        self.model.inodes.get_mut(&id).unwrap().loose = false;
                        self.steps.push(self.model.clone());
                        self.rename("tmp", &name);
                        anew = names.clone();
                    }
                    Err(_) => {
                        if !self.model.files.contains_key("tmp") {
                            self.model.make("tmp");
                        }
                        self.fail(&["tmp"]);
                    }
                }
            }
            5 | 6 if there.is_some() => {
                let data = bytes(tag, len.min(200_000));
                let new = data.clone();
                let done = self.call(format!("append {name} {}", new.len()), move || {
                    let mut file = OpenOptions::new().append(true).open(at)?;
                    file.write_all(&data)?;
                    close(file)
                });
                match done {
                    Ok(()) => self.model.change(there.unwrap(), |bytes| bytes.extend(new)),
                    Err(_) => self.fail(&[&name]),
                }
            }
            7 if there.is_some() => {
                let held = self.model.of(&name).unwrap().bytes.len() as u64;
                let offset = random.below(held + 1);
                let data = bytes(tag, len.min(60_000));
                let new = data.clone();
                let done = self.call(
                    format!("write {name} at {offset} {}", new.len()),
                    move || {
                        let file = OpenOptions::new().write(true).open(at)?;
                        file.write_all_at(&data, offset)?;
                        close(file)
                    },
                );
                match done {
                    Ok(()) => self.model.change(there.unwrap(), |bytes| {
                        let (from, to) = (offset as usize, offset as usize + new.len());
                        bytes.resize(bytes.len().max(to), 0);
                        bytes[from..to].copy_from_slice(&new);
                    }),
                    Err(_) => self.fail(&[&name]),
                }
            }
            8 | 9 if there.is_some() => {
                let held = self.model.of(&name).unwrap().bytes.len() as u64;
                let size = match random.one_in(4) {
                    true => held + random.below(50_000),
                    false => random.below(held + 1),
                };
                let done = self.call(format!("cut {name} to {size}"), move || {
                    let file = OpenOptions::new().write(true).open(at)?;
                    file.set_len(size)?;
                    close(file)
                });
                match done {
                    Ok(()) => self
                        .model
                        .change(there.unwrap(), |bytes| bytes.resize(size as usize, 0)),
                    Err(_) => self.fail(&[&name]),
                }
            }
            10 | 11 if there.is_some() && name != other => {
                names.push(other.clone());
                let done = self.call(format!("rename {name} {other}"), move || fs::rename(at, to));
                if done.is_ok() {
                    self.rename(&name, &other);
                }
            }
            12 if there.is_some() && self.model.of(&other).is_some() && name != other => {
                names.push(other.clone());
                let done = self.call(format!("exchange {name} {other}"), move || {
                    let path =
                        |path: &Path| std::ffi::CString::new(path.to_str().unwrap()).unwrap();
                    let (at, to) = (path(&at), path(&to));
                    let cwd = libc::AT_FDCWD;
                    match unsafe { libc::renameat2(cwd, at.as_ptr(), cwd, to.as_ptr(), 2) } {
                        0 => Ok(()),
                        _ => Err(std::io::Error::last_os_error()),
                    }
                });
                if done.is_ok() {
                    let files = &mut self.model.files;
                    let (first, second) = (files[&name], files[&other]);
                    files.insert(name.clone(), second);
                    files.insert(other.clone(), first);
                }
            }
            13 if there.is_some() && self.model.of(&other).is_none() => {
                names.push(other.clone());
                let done = self.call(format!("link {name} {other}"), move || {
                    fs::hard_link(at, to)
                });
                if done.is_ok() {
                    self.model.files.insert(other.clone(), there.unwrap());
                }
            }
            14 | 15 if there.is_some() => {
                let done = self.call(format!("remove {name}"), move || fs::remove_file(at));
                if done.is_ok() {
                    self.model.files.remove(&name);
                }
            }
            16 if there.is_some() => {
                let opened = self.call(
                    format!("open {name} as {}", self.handles.len()),
                    move || OpenOptions::new().read(true).write(true).open(at),
                );
                if let Ok(file) = opened {
                    self.handles.push((Arc::new(file), there.unwrap()));
                }
            }
            17 | 18 if !self.handles.is_empty() => {
                let which = random.below(self.handles.len() as u64) as usize;
                let (file, id) = self.handles[which].clone();
                names = self.names_of(id);
                let data = bytes(tag, len.min(3_000));
                let new = data.clone();
                let done = self.call(format!("write handle {which} {}", new.len()), move || {
                    file.write_all_at(&data, 0)
                });
                match done {
                    Ok(()) => self.model.change(id, |bytes| {
                        bytes.resize(bytes.len().max(new.len()), 0);
                        bytes[..new.len()].copy_from_slice(&new);
                    }),
                    Err(_) => self.model.inodes.get_mut(&id).unwrap().fail(),
                }
            }
            20 | 21 => {
                // As git keeps an object: a link in its place, then the first name goes.
                names.push(other.clone());
                let done = self.call(format!("link {name} {other}"), {
                    let at = at.clone();
                    move || fs::hard_link(at, to)
                });
                if done.is_ok() {
                    self.model.files.insert(other.clone(), there.unwrap());
                    self.steps.push(self.model.clone());
                    let gone = self.call(format!("remove {name}"), move || fs::remove_file(at));
                    if gone.is_ok() {
                        self.model.files.remove(&name);
                    }
                }
            }
            24 => {
                // A save that moves the old version aside first.
                names.push(other.clone());
                let data = bytes(tag, len);
                let new = data.clone();
                let aside = to.clone();
                let from = at.clone();
                let moved = self.call(format!("rename {name} {other}"), move || {
                    fs::rename(from, aside)
                });
                if moved.is_ok() {
                    self.rename(&name, &other);
                    self.steps.push(self.model.clone());
                    let done = self.call(format!("write {name} {len}"), move || write(&at, &data));
                    let id = self.model.make(&name);
                    match done {
                        Ok(()) => self.model.change(id, |bytes| *bytes = new),
                        Err(_) => self.fail(&[&name]),
                    }
                    self.steps.push(self.model.clone());
                    if done.is_ok() {
                        let gone =
                            self.call(format!("remove {other}"), move || fs::remove_file(to));
                        if gone.is_ok() {
                            self.model.files.remove(&other);
                        }
                    }
                }
            }
            22 | 23 => {
                // `byeol replace`, whose answer may never come.
                if name == "tmp" {
                    return;
                }
                names = vec!["tmp".to_string(), name.clone()];
                if names.iter().any(|name| doubted(self, name)) {
                    return self.blur(names);
                }
                let data = bytes(tag, len);
                let new = data.clone();
                let tmp = self.at("tmp");
                let made = self.call(format!("write tmp {len}"), {
                    let tmp = tmp.clone();
                    move || write(&tmp, &data)
                });
                let id = match self.model.files.get("tmp") {
                    Some(id) => *id,
                    None => self.model.make("tmp"),
                };
                match made {
                    Ok(()) => self.model.change(id, |bytes| *bytes = new),
                    Err(_) => self.fail(&["tmp"]),
                }
                self.steps.push(self.model.clone());
                if made.is_ok() {
                    let cut = random.one_in(3).then(|| random.below(30));
                    if cut.is_some() && random.one_in(8) {
                        self.patience = LONG_AWAY;
                    }
                    self.trouble |= cut.is_some();
                    self.away |= cut.is_some();
                    let proxy = self.proxy.clone();
                    let what = format!("replace {name} {len}, cut after {cut:?}");
                    let done = self.call(what, move || {
                        let version = byeol(&["file-version"], &[&at])?;
                        let cutter = std::thread::spawn(move || {
                            if let Some(after) = cut {
                                std::thread::sleep(Duration::from_millis(after));
                                proxy.cut();
                            }
                        });
                        let version = ["replace", "--if-version", version.trim()];
                        let done = byeol(&version, &[&tmp, &at]);
                        cutter.join().unwrap();

                        done
                    });
                    self.patience = AWAY;
                    match done {
                        Ok(_) => self.rename("tmp", &name),
                        // It went through or it did not.
                        Err(_) => self.blur(names.clone()),
                    }
                }
            }
            25 => {
                names.clear();
                let (from, to) = match self.model.dirs.iter().next().cloned() {
                    Some(from) if self.model.dirs.len() == 1 => {
                        let to = if from == "t" { "u" } else { "t" };
                        (from, to.to_string())
                    }
                    _ => return,
                };
                let inside = format!("{from}/");
                let files = self.model.files.clone();
                let files = files.iter().filter(|(name, _)| name.starts_with(&inside));
                names.extend([from.clone(), to.clone()]);
                let (at, there) = (self.at(&from), self.at(&to));
                let done = self.call(format!("rename {from} {to}"), move || fs::rename(at, there));
                for (name, id) in files {
                    let moved = name.replacen(&inside, &format!("{to}/"), 1);
                    names.extend([name.clone(), moved.clone()]);
                    if done.is_ok() {
                        self.model.files.remove(name);
                        self.model.files.insert(moved, *id);
                    }
                }
                if done.is_ok() {
                    self.model.dirs.remove(&from);
                    self.model.dirs.insert(to);
                }
            }
            26 => {
                names.clear();
                let full = |dir: &String| {
                    let inside = format!("{dir}/");
                    self.model
                        .files
                        .keys()
                        .any(|name| name.starts_with(&inside))
                };
                let Some(dir) = self.model.dirs.iter().find(|dir| !full(dir)).cloned() else {
                    return;
                };
                let at = self.at(&dir);
                // What the program lost there may be in the way.
                let doubt = self.blurred.iter().any(|name| name.starts_with(&dir));
                let before = self.trouble;
                self.trouble |= doubt;
                let done = self.call(format!("remove folder {dir}"), move || fs::remove_dir(at));
                self.trouble = before;
                match done {
                    Ok(()) => drop(self.model.dirs.remove(&dir)),
                    Err(_) => self.blur([dir]),
                }
            }
            27 if there.is_some() && random.one_in(2) => {
                // Sent up to a second later, unlike what a close leaves.
                let _ = self.call(format!("touch {name}"), move || {
                    support::set_mtime(&at, 1_000_000 + tag as i64)
                });
            }
            27 if there.is_some() => {
                let mode = *random.pick(&[0o600, 0o640, 0o755]);
                let done = self.call(format!("chmod {name} {mode:o}"), move || {
                    fs::set_permissions(at, std::os::unix::fs::PermissionsExt::from_mode(mode))
                });
                let inode = self.model.inodes.get_mut(&there.unwrap()).unwrap();
                inode.mode = done.is_ok().then_some(mode);
            }
            _ => {
                let folder = random.one_in(3);
                let which = match folder || there.is_none() {
                    true => self.at(""),
                    false => at,
                };
                let what = match folder || there.is_none() {
                    true => "the folder".to_string(),
                    false => name.clone(),
                };
                let done = self.call(format!("sync {what}"), move || {
                    File::open(which)?.sync_all()
                });
                match (done, self.model.of(&name)) {
                    (Ok(()), Some(inode)) if what == name => {
                        let synced = (inode.bytes.clone(), began);
                        self.synced.insert(name.clone(), synced);
                    }
                    // It heard that the file lost something, and not what.
                    (Err(_), Some(_)) if what == name => self.fail(&[&name]),
                    _ => {}
                }
                names.clear();
            }
        }
        // A file of which a loss was told is not what the program thinks, nor is what it makes of it.
        let told = self.notices();
        let alike: BTreeSet<String> = names.iter().flat_map(|name| self.alike(name)).collect();
        let lost = |name: &String| {
            let since = self.touched.get(name).copied().unwrap_or(0);

            self.unsure.contains(name) || self.told_since(&told, name, since)
        };
        let (sure, lost) = (!alike.iter().any(lost), alike.iter().any(lost));
        if self.acted {
            let alike = alike.iter().map(|name| (name.clone(), began));
            self.touched.extend(alike);
        }
        if lost {
            self.blur(alike);
        }
        let since = |name: &String| self.told_since(&told, name, began);
        if !sure && !anew.iter().any(since) {
            for name in anew {
                self.unsure.remove(&name);
            }
        }
        let model = &self.model;
        self.synced.retain(|name, (bytes, _)| {
            model
                .of(name)
                .is_some_and(|inode| !inode.loose && inode.bytes == *bytes)
        });
        self.steps.push(self.model.clone());
    }

    /// A name for a call: folders that are not there are made only now and then.
    fn pick(&self, random: &mut Random) -> String {
        let name = random.pick(&NAMES).to_string();
        match name.strip_prefix("t/") {
            Some(file) if self.model.dirs.contains("u") => format!("u/{file}"),
            Some(file) if self.model.dirs.is_empty() && random.one_in(2) => file.to_string(),
            _ => name,
        }
    }

    /// `name` and every other name of its file.
    fn alike(&self, name: &str) -> Vec<String> {
        let id = self.model.files.get(name);
        let others = id.map_or(Vec::new(), |id| self.names_of(*id));

        others.into_iter().chain([name.to_string()]).collect()
    }

    /// The program does not know what `names` lead to any more.
    fn blur(&mut self, names: impl IntoIterator<Item = String>) {
        for name in names {
            self.synced.remove(&name);
            self.blurred.insert(name.clone());
            self.unsure.insert(name);
        }
    }

    fn names_of(&self, id: Id) -> Vec<String> {
        let files = self.model.files.iter();

        files
            .filter(|(_, named)| **named == id)
            .map(|(name, _)| name.clone())
            .collect()
    }

    fn fail(&mut self, names: &[&str]) {
        for name in names {
            if let Some(id) = self.model.files.get(*name) {
                self.model.inodes.get_mut(id).unwrap().fail();
            }
        }
    }

    fn rename(&mut self, from: &str, to: &str) {
        let Some(id) = self.model.files.get(from).copied() else {
            return;
        };
        if self.model.files.get(to) == Some(&id) {
            return;
        }
        self.model.files.remove(from);
        if let Some(gone) = self.model.files.insert(to.to_string(), id)
            && !self.model.has_name(gone)
        {
            self.model.replaced.insert(gone, id);
        }
    }

    /// The files the server has of this mount, each with its inode number, its permissions and its time.
    fn inodes_on_server(&self) -> BTreeMap<String, (u64, u32, i64, Vec<u8>)> {
        let mut found = BTreeMap::new();
        let own = format!("{}-", self.base);
        for dir in ["", "s/", "t/", "u/", "both/"] {
            let path = match dir {
                "both/" => "/both".to_string(),
                dir => self.path(dir.trim_end_matches('/')),
            };
            for file in listed(self.server, &path, "file") {
                let name = file["name"].as_str().unwrap();
                let name = match (dir, name.strip_prefix(&own)) {
                    ("both/", None) => continue,
                    ("both/", Some(name)) => name,
                    _ => name,
                };
                let name = format!("{dir}{name}");
                let bytes = ask(self.server, "/file", &self.path(&name));
                let mode = file["mode"].as_u64().unwrap() as u32;
                let (ino, time) = (file["ino"].as_u64(), file["mtime_ns"].as_i64());
                found.insert(name, (ino.unwrap(), mode, time.unwrap(), bytes.unwrap()));
            }
        }

        found
    }

    /// Starts a round from what the server has.
    fn begin(&mut self) {
        let held = self.inodes_on_server();
        self.model = Model::default();
        let mut ids = HashMap::new();
        for dir in listed(self.server, &self.path(""), "dir") {
            let name = dir["name"].as_str().unwrap();
            if name != "s" {
                self.model.dirs.insert(name.to_string());
            }
        }
        for (name, (ino, .., bytes)) in held {
            if let Some(id) = ids.get(&ino) {
                self.model.files.insert(name, *id);
                continue;
            }
            let id = self.model.make(&name);
            ids.insert(ino, id);
            let inode = self.model.inodes.get_mut(&id).unwrap();
            inode.bytes = Arc::new(bytes);
            inode.versions = vec![Arc::clone(&inode.bytes)];
            inode.old = true;
        }
        self.synced.clear();
        self.unsure.clear();
        self.blurred.clear();
        self.touched.clear();
        self.steps = vec![self.model.clone()];
        self.since = self.log.len();
        let folder = self.dir.path().join(".mnt.byeol");
        for (id, _) in self.notices() {
            fs::remove_file(folder.join(format!("lost-{id}"))).unwrap();
        }
    }

    /// Waits until the mount has asked the server how things stand: before that it goes by the limit
    /// it last heard of.
    fn hears_of_the_limit(&self) {
        let deadline = Instant::now() + HANGS;
        loop {
            let output = Command::new(env!("CARGO_BIN_EXE_byeol"))
                .arg("status")
                .arg(self.dir.path().join("mnt"))
                .output()
                .unwrap();
            let status: Value = serde_json::from_slice(&output.stdout).unwrap_or_default();
            if status["checked"] == true {
                return;
            }
            assert!(Instant::now() < deadline, "{status}\n{}", self.story());
        }
    }

    /// Compares what the server has with what the programs were told.
    fn check(&self, killed: bool, limited: bool) -> Result<(), String> {
        let on_server = self.inodes_on_server();
        let modes: BTreeMap<&String, u32> = on_server
            .iter()
            .map(|(name, (_, mode, ..))| (name, *mode))
            .collect();
        let held: BTreeMap<String, Vec<u8>> = on_server
            .iter()
            .map(|(name, (.., bytes))| (name.clone(), bytes.clone()))
            .collect();
        let told = self.notices();
        let mark = fs::read(self.dir.path().join(".mnt.byeol/mark")).unwrap_or_default();
        let anything = killed && mark == b"1";
        // Losses that were counted and not named.
        let mut more: usize = (told.iter().flat_map(|(_, text)| text.lines()))
            .filter_map(|line| {
                line.strip_prefix("and ")?
                    .split(' ')
                    .next()?
                    .parse::<usize>()
                    .ok()
            })
            .sum();
        let model = &self.model;
        // A file is told under a name it had then.
        let told_after = |name: &str, since: u64| {
            let id = model.files.get(name);
            let had = self.steps.iter().flat_map(|step| &step.files);
            let had = had.filter(|(_, other)| id.is_some() && Some(*other) == id);
            let names: BTreeSet<&str> = had.map(|(name, _)| name.as_str()).chain([name]).collect();

            names.iter().any(|name| self.told_since(&told, name, since))
        };
        let told_of = |name: &str| told_after(name, 0);
        let named = |name: &str| {
            let since = self.touched.get(name).copied().unwrap_or(0);

            anything || told_after(name, since)
        };
        let saved = |name: &str| match (model.of(name), held.get(name)) {
            (Some(inode), Some(bytes)) => {
                let mode = inode
                    .mode
                    .is_none_or(|mode| modes[&name.to_string()] == mode);

                inode.loose || (*inode.bytes == *bytes && mode)
            }
            (None, None) => true,
            // A create that failed may have made the file.
            (Some(inode), None) => inode.loose,
            (None, Some(_)) => false,
        };
        // The server lost the new name of the folder it is in, which was told: it is under the old one.
        let went_along = |name: &str| {
            let there = ["t/", "u/"].iter().any(|dir| {
                let file = name.strip_prefix("t/").or(name.strip_prefix("u/"));
                let other = file.map(|file| format!("{dir}{file}"));
                let bytes = other.and_then(|other| held.get(&other));

                bytes
                    .is_some_and(|bytes| model.of(name).is_some_and(|inode| *inode.bytes == *bytes))
            });

            there && self.told_since(&told, "t", 0) && self.told_since(&told, "u", 0)
        };
        let mut wrong = self.wrong.clone();
        let refused = |line: &String| line.contains("(os error 30)");
        if self.log[self.since..].iter().any(refused)
            && !told.iter().any(|(_, text)| text.contains("was cut off"))
        {
            wrong.push("read-only for no reason".to_string());
        }
        let names: BTreeSet<&String> = model.files.keys().chain(held.keys()).collect();
        for name in names {
            if !saved(name)
                && !named(name)
                && !went_along(name)
                && !self.unsure.contains(name.as_str())
            {
                if more > 0 {
                    more -= 1;
                    continue;
                }
                let sizes = (
                    model.of(name).map(|inode| inode.bytes.len()),
                    held.get(name).map(Vec::len),
                );
                wrong.push(format!("{name}: neither saved nor named, {sizes:?}"));
            }
        }
        for (name, (bytes, at)) in &self.synced {
            // Told as lost before that sync: it was of the older file that the name leads to again.
            let since = self.touched.get(name).copied().unwrap_or(0);
            let before: Vec<_> = told.iter().filter(|(id, _)| id < at).cloned().collect();
            let older = self.told_since(&before, name, since);
            if held.get(name) != Some(&**bytes) && !self.unsure.contains(name) && !older {
                wrong.push(format!("{name}: synced and not there"));
            }
        }
        for (name, id) in &self.steps[0].files {
            let old = &self.steps[0].inodes[id];
            let touched = model.inodes[id].changed || model.inodes[id].loose;
            let there = held.values().any(|bytes| *bytes == *old.bytes);
            // A name it had may lead elsewhere since a change was refused, as the program was told.
            let had = self.steps.iter().flat_map(|step| &step.files);
            let mut had = had.filter(|(_, other)| *other == id);
            if touched || there || had.any(|(name, _)| self.blurred.contains(name)) {
                continue;
            }
            // It is gone: a program removed it, or put a file in its place that is whole.
            match self.steps.iter().position(|step| !step.has_name(*id)) {
                None => wrong.push(format!("{name}: the file from before is gone")),
                Some(removed) if !self.stood(removed, &held, *id) => wrong.push(format!(
                    "{name}: the file from before is gone for one that is not whole"
                )),
                Some(_) => {}
            }
        }
        for (name, bytes) in &held {
            // Bytes in line for the server are read when they go: of a file that was cut or removed
            // since there may be zeros, until that change arrives too. A file told as lost misses some.
            let told = self.blurred.contains(name) || told_of(name);
            if !told && !self.wrote(name, bytes, killed) {
                wrong.push(format!("{name}: holds bytes that nobody wrote to it"));
            }
        }
        if killed && !limited && !self.is_a_moment(&held) {
            wrong.push("the server stands where the mount never stood".to_string());
        }
        match wrong.is_empty() {
            true => Ok(()),
            false => Err(format!(
                "{}\nnotices: {told:?}\nmark: {}\nsaved: {:?}\n{}",
                wrong.join("\n"),
                String::from_utf8_lossy(&mark),
                held.iter()
                    .map(|(name, bytes)| (name, bytes.len()))
                    .collect::<Vec<_>>(),
                self.story()
            )),
        }
    }

    /// True when the name that file `old` had last before call `removed` leads on the server to what a
    /// program had there since: a whole file, or none.
    fn stood(&self, removed: usize, held: &BTreeMap<String, Vec<u8>>, old: Id) -> bool {
        let before = &self.steps[removed - 1].files;
        let names = before.iter().filter(|(_, id)| **id == old);

        names.map(|(name, _)| name).all(|name| {
            let mut since = self.steps[removed..].iter();
            // Removed, not replaced: what came to the name later may still be on its way.
            let free = !self.steps[removed].files.contains_key(name);
            self.blurred.contains(name)
                || (free && self.follows(removed, held, old))
                || !free
                    && since.any(|step| match (step.files.get(name), held.get(name)) {
                        (None, None) => true,
                        (Some(id), Some(bytes)) => {
                            let known = &self.model.inodes[id];
                            let whole = known.versions.iter().any(|version| **version == *bytes);

                            whole
                                || known.failed
                                || known.versions.len() > step.inodes[id].versions.len()
                        }
                        _ => false,
                    })
        })
    }

    /// True when a file that a program made where file `old` stood before, and that was there when `old`
    /// was removed by call `removed`, is whole on the server or gone since.
    fn follows(&self, removed: usize, held: &BTreeMap<String, Vec<u8>>, old: Id) -> bool {
        let now = &self.steps[removed - 1].files;
        let had = self.steps[..removed].iter().rev().map(|step| {
            let names = step.files.iter().filter(|(_, id)| **id == old);
            let names = names.map(|(name, _)| name);

            names.filter(|name| now.get(*name).is_some_and(|made| *made != old))
        });
        // The latest place of it where something stands counts.
        let had: Vec<&String> = had
            .map(Iterator::collect::<Vec<_>>)
            .find(|names| !names.is_empty())
            .unwrap_or_default();

        had.into_iter().all(|name| {
            let made = self.steps[removed - 1]
                .files
                .get(name)
                .filter(|id| **id != old);
            let Some(made) = made else {
                return true;
            };
            let known = &self.model.inodes[made];
            let still = self.steps[removed..]
                .iter()
                .all(|step| step.files.get(name) == Some(made));
            // The first version is what the file held before the round, or nothing.
            let before = self.steps[0].inodes.contains_key(made) && known.versions.len() == 1;
            let whole = || {
                held.get(name).is_some_and(|bytes| {
                    known.versions[usize::from(!before)..]
                        .iter()
                        .any(|version| **version == *bytes)
                })
            };

            !still || known.failed || self.blurred.contains(name) || whole()
        })
    }

    /// True when each of `bytes` was written there to a file that had this name, or may have been by a
    /// call that failed, or with `zeros` was not written yet.
    fn wrote(&self, name: &str, bytes: &[u8], zeros: bool) -> bool {
        let ids: BTreeSet<Id> = self
            .steps
            .iter()
            .filter_map(|step| step.files.get(name).copied())
            .collect();
        let known: Vec<&Inode> = ids.iter().map(|id| &self.model.inodes[id]).collect();
        if known.iter().any(|inode| inode.failed) {
            return true;
        }

        known.iter().any(|inode| {
            let versions = || inode.versions.iter().rev();
            versions().any(|version| **version == *bytes)
                || (bytes.iter().enumerate()).all(|(at, byte)| {
                    zeros && *byte == 0 || versions().any(|version| version.get(at) == Some(byte))
                })
        })
    }

    /// True when `held` is what the programs saw after one of their calls. A file may be at a later
    /// version already, and one may be on its way.
    fn is_a_moment(&self, held: &BTreeMap<String, Vec<u8>>) -> bool {
        self.steps.iter().any(|step| {
            // A create that failed may have made the file, and one that was removed again before it was
            // sent is never seen.
            let sure = |name: &&String| {
                let id = step.files.get(*name);
                // Nobody knows whether a replace without an answer went through.
                let known = !self.blurred.contains(*name);

                known
                    && !id.is_some_and(|id| {
                        let known = &self.model.inodes[id];
                        let unseen = !known.old && !held.contains_key(*name);

                        known.failed || (unseen && !self.model.has_name(*id))
                    })
            };
            let same = (step.files.keys().filter(sure)).eq(held.keys().filter(sure));
            let differs = step.files.iter().filter(|(name, id)| {
                let known = &self.model.inodes[id];
                let since = step.inodes[id].versions.len().max(1) - 1;

                !known.failed
                    && !self.blurred.contains(*name)
                    && held.contains_key(*name)
                    && !known.versions[since..]
                        .iter()
                        .any(|version| **version == held[*name])
            });

            same && differs.count() <= 1
        })
    }
}

impl Drop for Bay<'_> {
    fn drop(&mut self) {
        self.proxy.join();
        self.kill();
        self.proxy.cut();
    }
}

fn ask(server: &Server, what: &str, path: &str) -> Option<Vec<u8>> {
    let url = format!("http://{}/v1/disks/main{what}", server.admin);
    let request = ureq::get(&url).set(
        "Authorization",
        &format!("Bearer {}", support::ADMIN_SECRET),
    );
    let mut body = Vec::new();
    let answer = request.query("path", path).call().ok()?;
    answer.into_reader().read_to_end(&mut body).unwrap();

    Some(body)
}

/// The entries of a folder on the server that are a `kind`.
fn listed(server: &Server, path: &str, kind: &str) -> Vec<Value> {
    let path = path.trim_end_matches('/');
    let Some(listing) = ask(server, "/files", path) else {
        return Vec::new();
    };
    let mut listing: Value = serde_json::from_slice(&listing).unwrap();
    let mut entries = listing["files"].as_array_mut().unwrap().split_off(0);
    entries.retain(|entry| entry["kind"] == kind);

    entries
}

/// Runs `byeol` as a program does and returns what it printed.
fn byeol(args: &[&str], files: &[&Path]) -> std::io::Result<String> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_byeol"));
    let output = command.args(args).args(files).output()?;
    match output.status.success() {
        true => Ok(String::from_utf8_lossy(&output.stdout).into_owned()),
        false => Err(std::io::Error::other(
            String::from_utf8_lossy(&output.stderr).trim().to_string(),
        )),
    }
}

/// Closes `file` and hears what the mount says to that, which `drop` keeps to itself.
fn close(file: File) -> std::io::Result<()> {
    match unsafe { libc::close(file.into_raw_fd()) } {
        0 => Ok(()),
        _ => Err(std::io::Error::last_os_error()),
    }
}

/// `fs::write` by a program that looks at what the close says.
fn write(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let mut file = File::create(path)?;
    file.write_all(bytes)?;

    close(file)
}

/// Makes `path` free for a new file.
fn clear(path: &Path) -> std::io::Result<()> {
    match fs::remove_file(path) {
        Err(error) if error.kind() != std::io::ErrorKind::NotFound => Err(error),
        _ => Ok(()),
    }
}

/// Microseconds as the ids of notices count them.
fn now() -> u64 {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);

    now.unwrap().as_micros() as u64
}

fn limit(server: &Server, limits: Value) {
    let url = format!("http://{}/v1/disks/main", server.admin);
    let body = json!({ "limits": limits }).to_string();
    let request = ureq::put(&url)
        .set(
            "Authorization",
            &format!("Bearer {}", support::ADMIN_SECRET),
        )
        .set("Content-Type", "application/json");
    request.send_string(&body).unwrap();
}

/// Some limit near what the disk holds now, or none.
fn tighten(server: &Server, random: &mut Random) -> Value {
    let status: Value = serde_json::from_slice(&ask(server, "", "/").unwrap()).unwrap();
    let (bytes, inodes) = (status["bytes"].as_u64(), status["inodes"].as_u64());
    let room = *random.pick(&[0, 10, 3_000, 60_000, 250_000, 1_000_000]);
    let limits = match random.below(5) {
        0 => json!({ "inodes": inodes.unwrap() + random.below(3) }),
        1 => json!({ "bytes": bytes.unwrap() / 2 }),
        _ => json!({ "bytes": bytes.unwrap() + room }),
    };
    limit(server, limits.clone());

    limits
}

/// Runs one sequence. Ok holds how many calls it made, how many of them went through and in how many
/// rounds the server lost power.
fn sequence(seed: u64) -> Result<(u64, u64, u64), String> {
    // `fate` came later: with it apart the seeds from before go on meaning the same calls.
    let (mut random, mut fate) = (Random(seed), Random(!seed));
    let server = Server::start(false);
    server.may_crash(3 * ROUNDS);
    let mounts = 1 + random.below(2) as usize;
    let mut bays: Vec<Bay> = (0..mounts)
        .map(|number| Bay::new(&server, number, random.one_in(4)))
        .collect();
    let proxies: Vec<Proxy> = bays.iter().map(|bay| bay.proxy.clone()).collect();
    for bay in &mut bays {
        bay.proxies = proxies.clone();
    }
    assert!(server.put("/both/of-nobody", b""));
    bays.iter_mut().for_each(Bay::start);
    let mut tag = seed << 8;
    let mut dark = 0;
    // A file of nobody here, for a handle that forgot whose it is.
    assert!(server.put("/foreign", b"of someone else"));
    for round in 0..ROUNDS {
        limit(&server, json!({}));
        for bay in &mut bays {
            bay.hears_of_the_limit();
            bay.begin();
        }
        std::thread::sleep(Duration::from_millis(1_100 * random.below(2)));
        let (away, limited) = (random.below(3) > 0, random.below(3) > 0);
        let calls = 4 + random.below(22);
        let filled = random.below(calls);
        let crash = random.one_in(3).then(|| random.below(calls + 1));
        // Some calls after `crash` the server's machine loses what came since, unless a program asked
        // to have something on its disk meanwhile.
        let mut power =
            (crash.is_some_and(|at| at < calls) && fate.one_in(2)).then(|| fate.below(5));
        let mut before: Vec<usize> = Vec::new();
        let mut went_back = false;
        for bay in &mut bays {
            bay.limited = limited;
            bay.away = away || crash.is_some();
            bay.trouble |= away || limited || crash.is_some();
        }
        for call in 0..calls {
            if away && call == 1 {
                for bay in &mut bays {
                    bay.log.push("the server goes away".to_string());
                    bay.proxy.cut();
                }
            }
            if limited && call == filled {
                let limits = tighten(&server, &mut random);
                for bay in &mut bays {
                    bay.log.push(format!("limits {limits}"));
                }
            }
            if crash == Some(call) {
                let gone = Duration::from_millis(random.below(200));
                match power {
                    Some(_) => {
                        server.copy_folders();
                        before = bays.iter().map(|bay| bay.log.len()).collect();
                    }
                    None => {
                        for bay in &mut bays {
                            bay.log.push("the server is killed".to_string());
                        }
                        server.crash(gone);
                    }
                }
            }
            if let Some(at) = crash
                && power.is_some_and(|after| call == (at + after).min(calls - 1))
            {
                power = None;
                let durable =
                    |line: &String| line.starts_with("sync") || line.starts_with("replace");
                let asked = bays.iter().zip(&before);
                let asked = asked
                    .into_iter()
                    .any(|(bay, at)| bay.log[*at..].iter().any(durable));
                went_back = !asked;
                dark += u64::from(went_back);
                for bay in &mut bays {
                    let what = if asked { "is killed" } else { "loses power" };
                    bay.log.push(format!("the server {what}"));
                }
                match asked {
                    true => server.crash(Duration::ZERO),
                    false => server.lose_power(),
                }
            }
            tag += 1;
            let which = random.below(mounts as u64) as usize;
            bays[which].step(&mut random, tag);
            if random.one_in(6) {
                std::thread::sleep(Duration::from_millis(random.below(400)));
            }
        }
        // Nobody would be left to say what a server without power lost.
        let killed = random.one_in(2) && !went_back;
        for bay in &mut bays {
            bay.log.push("the server is back".to_string());
            bay.proxy.join();
        }
        if killed || crash == Some(calls) {
            std::thread::sleep(Duration::from_micros(random.below(60_000)));
        }
        if crash == Some(calls) {
            for bay in &mut bays {
                bay.log.push("the server is killed".to_string());
            }
            server.crash(Duration::from_millis(random.below(200)));
        }
        for bay in &mut bays {
            if killed {
                // What only the kernel holds goes with the mount, and nobody can say so.
                let open: Vec<Id> = bay.handles.iter().map(|(_, id)| *id).collect();
                for id in open.iter().filter(|_| bay.writeback) {
                    bay.model.inodes.get_mut(id).unwrap().fail();
                }
                bay.log.push("killed".to_string());
                bay.kill();
            } else {
                bay.handles.clear();
                let folder = bay.at("");
                let end = bay.call("the last sync".to_string(), move || {
                    File::open(folder)?.sync_all()
                });
                // It hears of what was lost, and of nothing else.
                if let (Err(error), true) = (end, bay.notices().is_empty()) {
                    bay.wrong
                        .push(format!("the last sync failed for no reason: {error}"));
                }
            }
        }
        std::thread::sleep(Duration::from_millis(60));
        for bay in &bays {
            bay.check(killed, limited)
                .map_err(|wrong| format!("seed {seed}, round {round}: {wrong}"))?;
        }
        if ask(&server, "/file", "/foreign").as_deref() != Some(b"of someone else") {
            return Err(format!(
                "seed {seed}: another file was written\n{}",
                bays[0].story()
            ));
        }
        limit(&server, json!({}));
        for bay in &mut bays {
            // One that lost its place only reads from then on.
            let cut_off = |(_, text): &(u64, String)| text.contains("was cut off");
            let ended = !killed && bay.notices().iter().any(cut_off);
            if ended {
                bay.log.push("mounted anew".to_string());
                bay.kill();
            }
            // One that lost something else goes on with files that miss bytes, and the next sync of
            // each says so, in whichever round that is.
            bay.lossy = !killed && !ended && (bay.lossy || !bay.notices().is_empty());
            bay.trouble = bay.lossy;
            if killed || ended {
                bay.start();
                continue;
            }
            // The kernel hears a moment later what it showed for nothing.
            let deadline = Instant::now() + Duration::from_secs(5);
            loop {
                let held = bay.inodes_on_server();
                let wrong = held.iter().find_map(|(name, (.., time, held))| {
                    let shown = fs::read(bay.at(name)).unwrap_or_default();
                    let at = fs::metadata(bay.at(name));
                    let at = at.map_or(0, |at| at.mtime() * 1_000_000_000 + at.mtime_nsec());

                    (shown != *held || at != *time).then_some((
                        name,
                        (shown.len(), at),
                        (held.len(), *time),
                    ))
                });
                let Some((name, shown, held)) = wrong else {
                    break;
                };
                if Instant::now() > deadline {
                    return Err(format!(
                        "seed {seed}, round {round}: the mount shows {name} with {shown:?} bytes and time, the server {held:?}\n{}",
                        bay.story()
                    ));
                }
                std::thread::sleep(Duration::from_millis(50));
            }
        }
    }

    let made = bays.iter().map(|bay| bay.calls.0).sum();
    let through = bays.iter().map(|bay| bay.calls.1).sum();

    Ok((made, through, dark))
}

fn number(name: &str) -> Option<u64> {
    std::env::var(name).ok().map(|value| value.parse().unwrap())
}

/// Runs `sequences` on several threads and says which failed.
fn run(seeds: Vec<u64>) {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let next = AtomicU64::new(0);
    let failed = Mutex::new(Vec::new());
    let (made, through) = (AtomicU64::new(0), AtomicU64::new(0));
    let (dark, darkened) = (AtomicU64::new(0), AtomicU64::new(0));
    std::thread::scope(|scope| {
        for _ in 0..number("BYEOL_WORKERS").unwrap_or(WORKERS) {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::SeqCst) as usize;
                    let Some(seed) = seeds.get(index) else {
                        return;
                    };
                    let ran = std::panic::catch_unwind(|| sequence(*seed));
                    let wrong = match ran {
                        Ok(Ok((calls, ok, rounds))) => {
                            dark.fetch_add(rounds, Ordering::SeqCst);
                            darkened.fetch_add(u64::from(rounds > 0), Ordering::SeqCst);
                            made.fetch_add(calls, Ordering::SeqCst);
                            through.fetch_add(ok, Ordering::SeqCst);
                            continue;
                        }
                        Ok(Err(wrong)) => wrong,
                        Err(panic) => {
                            let said = panic.downcast_ref::<String>().cloned();
                            format!("seed {seed}: {}", said.unwrap_or_default())
                        }
                    };
                    println!("FAILED {wrong}\n");
                    failed.lock().unwrap().push(*seed);
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    let (made, through) = (made.into_inner(), through.into_inner());
    println!("{through} of {made} calls went through");
    println!(
        "the server lost power in {} rounds of {} sequences",
        dark.into_inner(),
        darkened.into_inner()
    );
    assert!(
        failed.is_empty(),
        "{} of {} sequences: {failed:?}",
        failed.len(),
        seeds.len()
    );
    assert!(
        through * 100 >= made * FLOOR,
        "{through} of {made} calls went through"
    );
}

#[test]
fn whatever_was_answered_is_saved_or_named() {
    if let Some(seed) = number("BYEOL_SEED") {
        return run(vec![seed]);
    }
    let first = number("BYEOL_FIRST").unwrap_or(1);
    let count = number("BYEOL_SEQUENCES").unwrap_or(SEQUENCES);
    run(KNOWN.into_iter().chain(first..first + count).collect());
}
