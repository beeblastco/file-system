//! Random programs on real mounts, with a server that goes away or is killed, a disk that fills up and
//! mounts that are killed, against a model of what the programs were told. Whatever was answered ok is on the
//! server or named as lost, no other file is harmed for it, and a killed mount leaves the server
//! where the mount stood at some moment.
//!
//! A run of the suite takes `SEQUENCES` fixed seeds. For a long one, about 100 a minute on 4 cores:
//! `BYEOL_FIRST=1000 BYEOL_SEQUENCES=2000 BYEOL_WORKERS=20 cargo test --release --features faults
//! --test random_ops -- --nocapture`. `BYEOL_SEED=<seed>` runs one again.
//! Needs /dev/fuse, curl, and fusermount3 when not run as root.

mod support;

use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use support::Server;

/// Seeds that failed once.
const KNOWN: [u64; 2] = [6_037, 21_122];
const SEQUENCES: u64 = 24;
const WORKERS: u64 = 8;
const ROUNDS: usize = 3;
/// How long a call may take while the server is away before the server comes back for it, and how long
/// it may take then.
const AWAY: Duration = Duration::from_millis(500);
const HANGS: Duration = Duration::from_secs(40);
const NAMES: [&str; 6] = ["a", "b", "c", "tmp", "s/a", "s/b"];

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
    model: Model,
    proxy: Proxy,
    server: &'a Server,
    /// Paths whose files were synced, with the bytes they had.
    synced: BTreeMap<String, Arc<Vec<u8>>>,
    /// What each call left, for a mount that is killed.
    steps: Vec<Model>,
    /// Names used after a loss of their file was told, when the program could not know what they lead
    /// to.
    unsure: BTreeSet<String>,
    writeback: bool,
    log: Vec<String>,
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
        let state = dir.path().join("state");
        fs::create_dir(&state).unwrap();
        fs::set_permissions(&state, std::os::unix::fs::PermissionsExt::from_mode(0o700)).unwrap();

        Bay {
            base: format!("m{number}"),
            child: None,
            dir: dir,
            handles: Vec::new(),
            model: Model::default(),
            proxy: Proxy::start(server.mounts.clone()),
            server: server,
            synced: BTreeMap::new(),
            steps: Vec::new(),
            unsure: BTreeSet::new(),
            writeback: writeback,
            log: Vec::new(),
        }
    }

    fn at(&self, name: &str) -> PathBuf {
        self.dir.path().join("mnt").join(&self.base).join(name)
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
            .arg(self.dir.path().join("state"));
        if !self.writeback {
            command.arg("--no-writeback-cache");
        }
        let far = byeol::proto::unix_now() + 3600;
        command.arg(self.dir.path().join("mnt"));
        command.env("BYEOL_TOKEN", self.server.token_for(&self.base, far));
        self.child = Some(command.stderr(log).spawn().unwrap());
        let mounted = self.dir.path().join("mnt");
        wait("the mount", || {
            let mounts = fs::read_to_string("/proc/self/mounts").unwrap();
            mounts.contains(&format!(" {} ", mounted.display()))
        });
        let _ = fs::create_dir_all(self.at("s"));
        for dir in ["", "s"] {
            assert!(fs::read_dir(self.at(dir)).unwrap().count() < 1000);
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
        let folder = self.dir.path().join("state");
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
        let answered = answer.recv_timeout(AWAY).or_else(|_| {
            self.log
                .push("the server comes back for a call".to_string());
            self.proxy.join();
            answer.recv_timeout(HANGS)
        });
        let answered = answered.unwrap_or_else(|_| panic!("{what} hangs\n{}", self.story()));
        let error = answered.as_ref().err().map(|error| error.to_string());
        self.log
            .push(format!("{what}: {}", error.as_deref().unwrap_or("ok")));

        answered
    }

    fn story(&self) -> String {
        let log = fs::read_to_string(self.dir.path().join("log")).unwrap_or_default();

        format!("{}:\n  {}\n{log}", self.base, self.log.join("\n  "))
    }

    /// One random call of a program, and what it means when it is answered ok.
    fn step(&mut self, random: &mut Random, tag: u64) {
        let name = random.pick(&NAMES).to_string();
        let other = random.pick(&NAMES).to_string();
        let sizes = [0, 5, 700, 3_000, 60_000, 200_000];
        let len = match random.one_in(60) {
            true => 17 << 20,
            false => *random.pick(&sizes),
        };
        let (at, to) = (self.at(&name), self.at(&other));
        let there = self.model.files.get(&name).copied();
        let mut names = vec![name.clone()];
        let what = match (random.below(20), there, self.model.files.get(&other)) {
            (5..=16, None, _) | (13, _, Some(_)) | (12, _, None) => 0,
            (17 | 18, ..) if self.handles.is_empty() => 16,
            (what, ..) => what,
        };
        match what {
            0..=2 => {
                let data = bytes(tag, len);
                let new = data.clone();
                let done = self.call(format!("write {name} {len}"), move || fs::write(at, data));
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
                let saved = self.call(format!("save {name} {len}"), move || {
                    fs::write(&tmp, data)?;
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
                let open = OpenOptions::new().append(true).open(&at);
                let done = self.call(format!("append {name} {}", new.len()), move || {
                    let mut file = open?;
                    file.write_all(&data)?;
                    file.flush()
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
                        file.write_all_at(&data, offset)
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
                    OpenOptions::new().write(true).open(at)?.set_len(size)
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
                let options = OpenOptions::new().read(true).write(true).open(&at);
                if let Ok(file) = options {
                    self.log
                        .push(format!("open {name} as {}", self.handles.len()));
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
                        self.synced.insert(name.clone(), inode.bytes.clone());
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
        let lost = |name: &String| {
            let path = format!("/{}/{name}", self.base);
            let mut lines = told.iter().flat_map(|(_, text)| text.lines());

            self.unsure.contains(name) || lines.any(|line| line.contains(&path))
        };
        let alike = names
            .iter()
            .flat_map(|name| match self.model.files.get(name) {
                Some(id) => self.names_of(*id),
                None => Vec::new(),
            });
        let alike: Vec<String> = alike.chain(names.iter().cloned()).collect();
        if alike.iter().any(lost) {
            self.unsure.extend(alike);
        }
        let model = &self.model;
        self.synced.retain(|name, bytes| {
            model
                .of(name)
                .is_some_and(|inode| !inode.loose && inode.bytes == *bytes)
        });
        self.steps.push(self.model.clone());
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

    /// The files the server has below this mount's directory.
    fn on_server(&self) -> BTreeMap<String, Vec<u8>> {
        let files = self.inodes_on_server().into_iter();

        files.map(|(name, (_, bytes))| (name, bytes)).collect()
    }

    fn inodes_on_server(&self) -> BTreeMap<String, (u64, Vec<u8>)> {
        let mut found = BTreeMap::new();
        for dir in ["", "s/"] {
            let path = format!("/{}/{dir}", self.base);
            let Some(listing) = ask(self.server, "/files", path.trim_end_matches('/')) else {
                continue;
            };
            let listing: Value = serde_json::from_slice(&listing).unwrap();
            for file in listing["files"].as_array().unwrap() {
                if file["kind"] == "file" {
                    let name = format!("{dir}{}", file["name"].as_str().unwrap());
                    let bytes = ask(self.server, "/file", &format!("/{}/{name}", self.base));
                    found.insert(name, (file["ino"].as_u64().unwrap(), bytes.unwrap()));
                }
            }
        }

        found
    }

    /// Starts a round from what the server has.
    fn begin(&mut self) {
        let held = self.inodes_on_server();
        self.model = Model::default();
        let mut ids = HashMap::new();
        for (name, (ino, bytes)) in held {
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
        self.steps = vec![self.model.clone()];
        let folder = self.dir.path().join("state");
        for (id, _) in self.notices() {
            fs::remove_file(folder.join(format!("lost-{id}"))).unwrap();
        }
    }

    /// Compares what the server has with what the programs were told.
    fn check(&self, killed: bool, limited: bool) -> Result<(), String> {
        let held = self.on_server();
        let told: Vec<String> = self.notices().into_iter().map(|(_, text)| text).collect();
        let mark = fs::read(self.dir.path().join("state/mark")).unwrap_or_default();
        let anything = (killed && mark == b"1") || told.iter().any(|text| text.contains("\nand "));
        let model = &self.model;
        // A file is told under a name it had then.
        let told_of = |name: &str| {
            let id = model.files.get(name);
            let had = self.steps.iter().flat_map(|step| &step.files);
            let had = had.filter(|(_, other)| Some(*other) == id);
            let names: BTreeSet<&str> = had.map(|(name, _)| name.as_str()).chain([name]).collect();
            let lines = || told.iter().flat_map(|text| text.lines());

            names.iter().any(|name| {
                let path = format!("/{}/{name}", self.base);
                lines().any(|line| line.contains(&path))
            })
        };
        let named = |name: &str| anything || told_of(name);
        let saved = |name: &str| match (model.of(name), held.get(name)) {
            (Some(inode), Some(bytes)) => inode.loose || *inode.bytes == *bytes,
            (None, None) => true,
            // A create that failed may have made the file.
            (Some(inode), None) => inode.loose,
            (None, Some(_)) => false,
        };
        let mut wrong = Vec::new();
        let names: BTreeSet<&String> = model.files.keys().chain(held.keys()).collect();
        for name in names {
            if !saved(name) && !named(name) && !self.unsure.contains(name.as_str()) {
                let sizes = (
                    model.of(name).map(|inode| inode.bytes.len()),
                    held.get(name).map(Vec::len),
                );
                wrong.push(format!("{name}: neither saved nor named, {sizes:?}"));
            }
        }
        for (name, bytes) in &self.synced {
            if held.get(name) != Some(&**bytes) && !self.unsure.contains(name) {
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
            if touched || there || had.any(|(name, _)| self.unsure.contains(name)) {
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
            let told = self.unsure.contains(name) || told_of(name);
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
            self.unsure.contains(name)
                || free
                || since.any(|step| match (step.files.get(name), held.get(name)) {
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

                !id.is_some_and(|id| {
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

fn wait(what: &str, done: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(30);
    while !done() {
        assert!(Instant::now() < deadline, "waited in vain for {what}");
        std::thread::sleep(Duration::from_millis(3));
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

fn sequence(seed: u64) -> Result<(), String> {
    let mut random = Random(seed);
    let server = Server::start(false);
    server.may_crash(3 * ROUNDS);
    let mounts = 1 + random.below(2) as usize;
    let mut bays: Vec<Bay> = (0..mounts)
        .map(|number| Bay::new(&server, number, random.one_in(4)))
        .collect();
    bays.iter_mut().for_each(Bay::start);
    let mut tag = seed << 8;
    // A file of nobody here, for a handle that forgot whose it is.
    assert!(server.put("/foreign", b"of someone else"));
    for round in 0..ROUNDS {
        limit(&server, json!({}));
        for bay in &mut bays {
            bay.begin();
        }
        std::thread::sleep(Duration::from_millis(1_100 * random.below(2)));
        let (away, limited) = (random.below(3) > 0, random.below(3) > 0);
        let calls = 4 + random.below(22);
        let filled = random.below(calls);
        let crash = random.one_in(3).then(|| random.below(calls + 1));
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
                for bay in &mut bays {
                    bay.log.push("the server is killed".to_string());
                }
                server.crash(Duration::from_millis(random.below(200)));
            }
            tag += 1;
            let which = random.below(mounts as u64) as usize;
            bays[which].step(&mut random, tag);
            if random.one_in(6) {
                std::thread::sleep(Duration::from_millis(random.below(400)));
            }
        }
        let killed = random.one_in(2);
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
                let _ = bay.call("the end".to_string(), move || {
                    File::open(folder)?.sync_all()
                });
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
            if killed {
                bay.start();
                continue;
            }
            // The kernel hears a moment later what it showed for nothing.
            let deadline = Instant::now() + Duration::from_secs(5);
            loop {
                let held = bay.on_server();
                let wrong = held.iter().find_map(|(name, held)| {
                    let shown = fs::read(bay.at(name)).unwrap_or_default();

                    (shown != *held).then_some((name, shown.len(), held.len()))
                });
                let Some((name, shown, held)) = wrong else {
                    break;
                };
                if Instant::now() > deadline {
                    return Err(format!(
                        "seed {seed}, round {round}: the mount shows {name} with {shown} bytes, the server {held}\n{}",
                        bay.story()
                    ));
                }
                std::thread::sleep(Duration::from_millis(50));
            }
        }
    }

    Ok(())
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
                        Ok(Ok(())) => continue,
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
    assert!(
        failed.is_empty(),
        "{} of {} sequences: {failed:?}",
        failed.len(),
        seeds.len()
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
