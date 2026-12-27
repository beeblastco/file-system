//! Edits through a mount that must not lose another writer's change: `file-system file-version` and
//! `file-system replace`, against the file API, other mounts and this mount's own unshipped
//! changes.

mod common;
mod support;

use common::Harness;
use file_system::client::replace::{REPLACE_IF, encode};
use file_system::proto::{Kind, ROOT_INO};
use std::fs::{self, File};
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::path::Path;
use std::process::{Child, Command, Output, Stdio};
use std::time::{Duration, Instant};
use support::{Mount, Proxy, Server};

/// What `file-system replace` exits with when the file changed since the version.
const CHANGED: Option<i32> = Some(3);

/// Appends lines to a file it keeps open, from a process of its own: a file this process holds is
/// closed in every child it starts, and a close makes the mount send what it kept back.
struct Appender(Child);

impl Appender {
    fn append(&mut self, line: &str) {
        writeln!(self.0.stdin.as_mut().unwrap(), "{line}").unwrap();
        let mut done = vec![0u8; line.len() + 1];
        let said = self.0.stderr.as_mut().unwrap().read_exact(&mut done);
        said.unwrap();
    }

    fn open(file: &Path) -> Appender {
        // tee writes to its files in order, and duplicates no descriptor, as a shell would.
        let mut child = Command::new("tee");
        child.arg("-a").arg(file).arg("/dev/stderr");
        child.stdin(Stdio::piped()).stdout(Stdio::null());
        child.stderr(Stdio::piped());

        Appender(child.spawn().unwrap())
    }
}

impl Drop for Appender {
    fn drop(&mut self) {
        drop(self.0.stdin.take());
        let _ = self.0.wait();
    }
}

fn file_system(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args(args)
        .output()
        .unwrap()
}

fn shown(path: &Path) -> &str {
    path.to_str().unwrap()
}

fn version(file: &Path) -> String {
    let output = file_system(&["file-version", shown(file)]);
    let said = String::from_utf8_lossy(&output.stderr).to_string();
    assert!(output.status.success(), "file-version: {said}");

    String::from_utf8(output.stdout).unwrap().trim().to_string()
}

fn replace(version: &str, new: &Path, file: &Path) -> Output {
    file_system(&["replace", "--if-version", version, shown(new), shown(file)])
}

/// Starts an edit of `file` as an edit tool does: takes its version, reads it, and writes the
/// new content, the old with `added` at its end, beside it. `between` then runs before the edit
/// is put in place. Returns what `file-system replace` answered.
fn edit(file: &Path, added: &str, between: impl FnOnce()) -> Output {
    let seen = version(file);
    let text = fs::read_to_string(file).unwrap();
    let new = file.with_extension(format!("{}.new", added.trim()));
    fs::write(&new, format!("{text}{added}")).unwrap();
    between();
    let output = replace(&seen, &new, file);
    let _ = fs::remove_file(&new);

    output
}

fn eventually(what: &str, check: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(20);
    while !check() {
        assert!(Instant::now() < deadline, "never came: {what}");
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// A replace that the kernel turns down marks the file for no later rename (seed 710567), and one of a
/// file by another name of it, which the kernel answers itself, is not told as done.
#[test]
fn a_replace_that_renames_nothing_leaves_nothing_behind() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let outside = tempfile::tempdir().unwrap();
    fs::write(outside.path().join("file"), "x").unwrap();
    let (new, file) = (mount.path().join("new"), mount.path().join("file"));
    fs::write(&new, "one").unwrap();
    fs::hard_link(&new, &file).unwrap();
    let seen = version(&file);
    let far = replace(&seen, &new, &outside.path().join("file"));
    assert_eq!(far.status.code(), Some(1), "{far:?}");
    let same = replace(&seen, &new, &file);
    assert_eq!(same.status.code(), Some(1), "{same:?}");
    fs::rename(&file, mount.path().join("other")).unwrap();
}

/// A replace that brings the new file from a folder whose entries the mount does not have, as each change
/// by others leaves one with more than an answer holds: while it lists them again, and when that broke
/// off. The version is looked at all the same.
#[test]
fn a_replace_from_a_folder_that_is_not_listed_looks_at_the_version() {
    let server = Server::start_with(false, Some("few-entries"));
    let proxy = Proxy::start(server.mounts.clone());
    let Some(mount) = Mount::start(&proxy.address, &server.token(), &[]) else {
        return;
    };
    let (new, file) = (mount.path().join("tmp/new"), mount.path().join("file"));
    fs::create_dir(mount.path().join("tmp")).unwrap();
    for round in 0..16u64 {
        assert!(server.put("/file", b"old"));
        let old = || fs::read(&file).is_ok_and(|held| held == b"old");
        eventually("the old file", old);
        fs::write(&new, "edit").unwrap();
        let seen = version(&file);
        let (ino, ctime_ns) = seen.split_once('-').unwrap();
        let open = File::open(&new).unwrap();
        open.sync_all().unwrap();
        let mut bytes = encode(ino.parse().unwrap(), ctime_ns.parse().unwrap());
        let armed = unsafe { libc::ioctl(open.as_raw_fd(), REPLACE_IF as _, bytes.as_mut_ptr()) };
        assert_eq!(armed, 0);
        // The kernel knows the name for a second from here on, and does not ask for it.
        assert!(new.exists());
        proxy.slow(Duration::from_millis(40));
        assert!(server.put("/file", b"newer") && server.put(&format!("/tmp/{round}"), b""));
        // The answer without the entries takes about 160 ms, the listing 80 more.
        std::thread::sleep(Duration::from_millis(140 + 8 * round));
        let done = std::thread::scope(|scope| {
            if round % 2 == 1 {
                proxy.cut();
                scope.spawn(|| {
                    std::thread::sleep(Duration::from_millis(100));
                    proxy.join();
                });
            }

            fs::rename(&new, &file)
        });
        proxy.slow(Duration::ZERO);
        assert_eq!(server.read("/file").unwrap(), b"newer", "{round}: {done:?}");
        assert!(done.is_err(), "{round}");
        assert_eq!(fs::read(&new).unwrap(), b"edit");
    }
}

/// An API write that lands after the edit read the file, and before its rename, stays: the edit
/// is refused, and one made again on the new content goes through.
#[test]
fn an_edit_never_overwrites_an_api_write() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let file = mount.path().join("notes.txt");
    assert!(server.put("/notes.txt", b"one\n"));
    eventually("the file on the mount", || file.exists());

    let refused = edit(&file, "edit\n", || {
        assert!(server.put("/notes.txt", b"one\napi\n"));
    });
    assert_eq!(server.read("/notes.txt").unwrap(), b"one\napi\n");
    assert_eq!(refused.status.code(), CHANGED);
    let said = String::from_utf8_lossy(&refused.stderr).to_string();
    assert!(said.contains("changed since that version"), "{said}");

    let done = edit(&file, "edit\n", || {});
    assert!(done.status.success(), "{done:?}");
    assert_eq!(server.read("/notes.txt").unwrap(), b"one\napi\nedit\n");
    assert_eq!(fs::read(&file).unwrap(), b"one\napi\nedit\n");
}

/// What the API does to a file, and what is left of it.
type Case<'a> = (&'a str, &'a dyn Fn(), Option<&'a [u8]>);

/// The same against an append, a delete, a rename over the file and a mode change by the API.
#[test]
fn an_edit_is_refused_after_any_api_change() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"])
    else {
        return;
    };
    let file = mount.path().join("f.txt");
    let api = |method: &str, path: &str| {
        let done = server.api(method, path, None);
        assert!(done.is_some(), "{method} {path}");
    };
    let cases: [Case; 4] = [
        (
            "append",
            &|| assert!(server.append("/f.txt", b"more")),
            Some(b"onemore"),
        ),
        (
            "delete",
            &|| api("DELETE", "/v1/disks/main/file?path=/f.txt"),
            None,
        ),
        (
            "rename over",
            &|| {
                assert!(server.put("/other", b"other"));
                let body = serde_json::json!({ "from": "/other", "to": "/f.txt" });
                assert!(server.post_json("/v1/disks/main/rename", &body).is_some());
            },
            Some(b"other"),
        ),
        (
            "chmod",
            &|| api("PATCH", "/v1/disks/main/file?path=/f.txt&mode=384"),
            Some(b"one"),
        ),
    ];
    for (what, change, left) in cases {
        assert!(server.put("/f.txt", b"one"));
        eventually("the file as put", || {
            fs::read(&file).is_ok_and(|bytes| bytes == b"one")
        });
        let refused = edit(&file, "edit", change);
        assert_eq!(refused.status.code(), CHANGED, "{what}: {refused:?}");
        assert_eq!(server.read("/f.txt").as_deref(), left, "{what}");
    }
}

/// `"replace": false` moves nothing onto anything but a directory onto an empty one, and leaves both as they
/// were. A rename onto itself, one to a name in other letters and one without the field stay as they are.
#[test]
fn a_rename_that_may_not_replace_leaves_what_is_there() {
    let harness = Harness::start(&[]);
    assert_eq!(harness.json("PUT", "/v1/disks/main", None).0, 201);
    let file = |method: &str, path: &str, body: Option<&[u8]>| {
        let path = format!("/v1/disks/main/file?path={path}");
        harness.http(method, &path, body, &[])
    };
    let put = |path: &str| assert_eq!(file("PUT", path, Some(path.as_bytes())).0, 200);
    let rename = |from: &str, to: &str, replace: Option<bool>| {
        let mut body = serde_json::json!({ "from": from, "to": to });
        if let Some(replace) = replace {
            body["replace"] = replace.into();
        }
        let answer = harness.json("POST", "/v1/disks/main/rename", Some(body));
        let said = |name: &str| answer.1[name].as_str().unwrap_or_default();
        (answer.0, format!("{} {}", said("code"), said("path")))
    };
    let tree = || {
        let path = "/v1/disks/main/files?path=/&recursive=1";
        harness.json("GET", path, None).1["files"].clone()
    };
    for path in ["/a", "/b", "/full/x", "/dir/y", "/empty/z"] {
        put(path);
    }
    assert_eq!(file("DELETE", "/empty/z", None).0, 200);
    let mount = harness.connect(&harness.token("main", true), "m");
    let mut mount = mount.unwrap();
    mount.commit_create(ROOT_INO, "pipe", Kind::Fifo);
    mount.bye();

    let before = tree();
    let onto = [
        ("/a", "/b", "/b"),
        ("/a", "/empty", "/empty"),
        ("/a", "/full", "/full"),
        ("/a", "/pipe", "/pipe"),
        ("/dir", "/full", "/full"),
        ("/dir", "/b", "/b"),
        // A file above the destination is in the way too.
        ("/a", "/b/below/it", "/b"),
        ("/dir", "/full/x/y", "/full/x"),
    ];
    for (from, to, path) in onto {
        let exists = (409, format!("exists {path}"));
        assert_eq!(rename(from, to, Some(false)), exists, "{from} {to}");
    }
    assert_eq!(rename("/nothing", "/b", Some(false)).0, 404);
    assert_eq!(tree(), before);
    for (from, to) in [("/a", "/a"), ("/dir", "/dir")] {
        for replace in [None, Some(true), Some(false)] {
            assert_eq!(rename(from, to, replace).0, 200, "{from}");
        }
    }
    assert_eq!(rename("/dir", "/dir/below", Some(false)).0, 400);
    assert_eq!(rename("/dir", "/empty", Some(false)).0, 200);
    assert_eq!(rename("/empty", "/dir", Some(false)).0, 200);
    assert_eq!(rename("/a", "/A", Some(false)).0, 200);
    assert_eq!(rename("/A", "/made/for/it", Some(false)).0, 200);
    assert_eq!(rename("/made/for/it", "/full", None).0, 400);
    assert_eq!(rename("/made/for/it", "/dir/y/z", None).0, 400);
    assert_eq!(rename("/made/for/it", "/b", None).0, 200);
    assert_eq!(file("GET", "/b", None), (200, b"/a".to_vec()));
}

/// Several files are renamed to one name at the same time: one gets it, the others hear that it is taken,
/// and each of them is still where it was.
#[test]
fn of_renames_to_one_name_a_single_one_goes_through() {
    let harness = Harness::start(&[]);
    assert_eq!(harness.json("PUT", "/v1/disks/main", None).0, 201);
    for round in 0..30 {
        let answers: Vec<u16> = std::thread::scope(|scope| {
            let racers = [0, 1, 2, 3].map(|racer| {
                let from = format!("/{round}-{racer}");
                let path = format!("/v1/disks/main/file?path={from}");
                let put = harness.http("PUT", &path, Some(from.as_bytes()), &[]);
                assert_eq!(put.0, 200);
                let to = format!("/{round}");
                let body = serde_json::json!({ "from": from, "to": to, "replace": false });
                let harness = &harness;
                scope.spawn(move || harness.json("POST", "/v1/disks/main/rename", Some(body)).0)
            });

            racers.map(|racer| racer.join().unwrap()).into()
        });
        let won = answers.iter().filter(|status| **status == 200).count();
        assert_eq!(won, 1, "{answers:?}");
        for (racer, status) in answers.iter().enumerate() {
            let path = format!("/v1/disks/main/file?path=/{round}-{racer}");
            let left = harness.http("GET", &path, None, &[]).0;
            assert_eq!(
                (*status, left),
                if left == 404 { (200, 404) } else { (409, 200) }
            );
        }
    }
}

/// A mount makes the destination and has not sent it when the rename comes: the server has it send that
/// first, so the rename sees it. It never replaces what a program was told is written.
#[test]
fn a_rename_sees_what_a_mount_made_at_the_destination() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    for round in 0..10 {
        let (from, to) = (format!("/from-{round}"), format!("/to-{round}"));
        assert!(server.put(&from, b"moved"));
        eventually("the file", || mount.path().join(&from[1..]).exists());
        fs::write(mount.path().join(&to[1..]), b"made by the mount").unwrap();
        let body = serde_json::json!({ "from": from, "to": to, "replace": false });
        let renamed = server.post_json("/v1/disks/main/rename", &body);
        assert!(renamed.is_none(), "{round}");
        assert_eq!(server.read(&to).as_deref(), Some(&b"made by the mount"[..]));
        assert_eq!(server.read(&from).as_deref(), Some(&b"moved"[..]));
    }
}

/// A change of the same mount that it has not shipped yet counts: with the whole lease, whose
/// closes do not wait for the server, in the kernel's writeback cache, and inside a directory
/// the mount changes alone. The edit made again goes through in each, and the mount goes on.
#[test]
fn an_edit_sees_unshipped_changes_of_its_own_mount() {
    let server = Server::start(false);
    let Some(alone) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    check_own_changes(&server, &alone, "whole");
    let Some(_other) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    check_own_changes(&server, &alone, "shared");
}

fn check_own_changes(server: &Server, mount: &Mount, dir: &str) {
    let made = mount.path().join(dir);
    fs::create_dir(&made).unwrap();
    let file = made.join("f");
    fs::write(&file, "one\n").unwrap();
    let refused = edit(&file, "edit\n", || {
        fs::write(&file, "one\nshell\n").unwrap()
    });
    assert_eq!(refused.status.code(), CHANGED, "{dir}: {refused:?}");
    assert_eq!(fs::read(&file).unwrap(), b"one\nshell\n");
    let done = edit(&file, "edit\n", || {});
    assert!(done.status.success(), "{dir}: {done:?}");
    let path = format!("/{dir}/f");
    assert_eq!(server.read(&path).unwrap(), b"one\nshell\nedit\n");
    for index in 0..20 {
        fs::write(made.join(format!("after-{index}")), "x").unwrap();
    }
    fs::remove_file(&file).unwrap();
    fs::File::open(&made).unwrap().sync_all().unwrap();
    assert!(server.read(&path).is_none(), "{dir}: the delete was lost");
    assert!(server.read(&format!("/{dir}/after-19")).is_some());
}

/// Changes of another mount count too: a write, a delete, and a write it still keeps back in a
/// directory it changes alone, which the replace makes it ship first.
#[test]
fn an_edit_never_overwrites_another_mounts_write() {
    let server = Server::start(false);
    let Some(a) = Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"]) else {
        return;
    };
    let Some(b) = Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"]) else {
        return;
    };
    fs::create_dir(b.path().join("held")).unwrap();
    for name in ["plain", "held/f"] {
        let (ours, theirs) = (a.path().join(name), b.path().join(name));
        fs::write(&theirs, "one\n").unwrap();
        eventually("the file on the other mount", || {
            fs::read(&ours).is_ok_and(|bytes| bytes == b"one\n")
        });
        let refused = edit(&ours, "edit\n", || fs::write(&theirs, "theirs\n").unwrap());
        assert_eq!(refused.status.code(), CHANGED, "{name}: {refused:?}");
        assert_eq!(server.read(&format!("/{name}")).unwrap(), b"theirs\n");
        let done = edit(&ours, "edit\n", || {});
        assert!(done.status.success(), "{name}: {done:?}");
        eventually("the edit on the other mount", || {
            fs::read(&theirs).is_ok_and(|bytes| bytes == b"theirs\nedit\n")
        });
        let gone = edit(&ours, "edit\n", || fs::remove_file(&theirs).unwrap());
        assert_eq!(gone.status.code(), CHANGED, "{name}: {gone:?}");
        assert!(server.read(&format!("/{name}")).is_none(), "{name} is back");
    }
}

/// Editors on two mounts, edits through the API and appends of the API at once: every edit that
/// was said to go through is in the file at the end, once.
#[test]
fn concurrent_edits_lose_nothing() {
    const EDITS: usize = 25;
    let server = Server::start(false);
    let token = server.token();
    let mounts: Vec<Mount> = (0..2)
        .filter_map(|_| Mount::start(&server.mounts, &token, &["--no-writeback-cache"]))
        .collect();
    if mounts.len() < 2 {
        return;
    }
    assert!(server.put("/log", b""));
    for mount in &mounts {
        eventually("the log", || mount.path().join("log").exists());
    }
    let refusals = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for (index, mount) in mounts.iter().enumerate() {
            for editor in 0..2 {
                let (file, refusals) = (mount.path().join("log"), &refusals);
                scope.spawn(move || {
                    for round in 0..EDITS {
                        let line = format!("m{index}-{editor}-{round}\n");
                        loop {
                            let output = edit(&file, &line, || {});
                            if output.status.success() {
                                break;
                            }
                            assert_eq!(output.status.code(), CHANGED, "{output:?}");
                            refusals.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        }
                    }
                });
            }
        }
        scope.spawn(|| {
            for round in 0..EDITS {
                assert!(server.append("/log", format!("api-{round}\n").as_bytes()));
                std::thread::sleep(Duration::from_millis(30));
            }
        });
    });
    let text = String::from_utf8(server.read("/log").unwrap()).unwrap();
    let mut lines: Vec<&str> = text.lines().collect();
    lines.sort_unstable();
    let total = lines.len();
    lines.dedup();
    println!("{total} edits, {refusals:?} refused and made again");
    assert_eq!((total, lines.len()), (5 * EDITS, 5 * EDITS), "{text}");
}

/// The commands say what is wrong: a file that is not on a mount, no version, a read-only mount.
/// A symlink stands for the file it names.
#[test]
fn replace_says_what_is_wrong() {
    let outside = tempfile::tempdir().unwrap();
    let plain = outside.path().join("plain");
    fs::write(&plain, "x").unwrap();
    let output = file_system(&["file-version", shown(&plain)]);
    assert_eq!(output.status.code(), Some(1));
    let said = String::from_utf8_lossy(&output.stderr).to_string();
    assert!(said.contains("not on a file-system mount"), "{said}");
    assert_eq!(replace("no", &plain, &plain).status.code(), Some(1));

    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let (file, link) = (mount.path().join("f"), mount.path().join("link"));
    fs::write(&file, "one").unwrap();
    std::os::unix::fs::symlink("f", &link).unwrap();
    let done = edit(&link, " two", || {});
    assert!(done.status.success(), "{done:?}");
    assert!(fs::symlink_metadata(&link).unwrap().is_symlink());
    assert_eq!(fs::read(&file).unwrap(), b"one two");
    let Some(reader) = Mount::start(&server.mounts, &server.read_token(), &[]) else {
        return;
    };
    let written = version(&file);
    let seen = version(&reader.path().join("f"));
    assert_eq!(seen, written);
}

/// Lines another mount appended through a file it keeps open, without fsync, are in the version
/// the edit reads, or refuse it: a line whose write returned before the edit was put in place is
/// never dropped with the file that went. The writer looks at the disk after each line: while the
/// old content is still there, the line came first.
#[test]
fn an_edit_keeps_what_another_mount_has_not_sent() {
    let server = Server::start(false);
    let start = || Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"]);
    let (Some(a), Some(b)) = (start(), start()) else {
        return;
    };
    let mut refused = 0;
    for round in 0..12 {
        let (name, api) = (format!("log-{round}"), format!("/log-{round}"));
        assert!(server.put(&format!("{api}&mode=438"), b"marker-0\n"));
        let (ours, theirs) = (a.path().join(&name), b.path().join(&name));
        for path in [&ours, &theirs] {
            eventually("the log", || path.exists());
        }
        let stop = std::sync::atomic::AtomicBool::new(false);
        let ordering = std::sync::atomic::Ordering::SeqCst;
        let (output, first) = std::thread::scope(|scope| {
            let until = Instant::now() + Duration::from_secs(30);
            let (stop, theirs, api, server) = (&stop, &theirs, &api, &server);
            let writer = scope.spawn(move || {
                let mut file = Appender::open(theirs);
                let mut before = Vec::new();
                for line in 0.. {
                    if stop.load(ordering) || Instant::now() >= until {
                        break;
                    }
                    // Quiet around the edit in half of the rounds, so that some go through.
                    if round % 2 == 0 && line >= 40 {
                        std::thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    file.append(&format!("L{line}"));
                    if server.read(api).unwrap().starts_with(b"marker-0\n") {
                        before.push(line);
                    }
                }

                before
            });
            std::thread::sleep(Duration::from_millis(100 + 10 * round));
            let seen = version(&ours);
            let text = fs::read_to_string(&ours).unwrap();
            let new = ours.with_extension("new");
            fs::write(&new, text.replace("marker-0", "marker-1")).unwrap();
            let output = replace(&seen, &new, &ours);
            let _ = fs::remove_file(&new);
            stop.store(true, ordering);

            (output, writer.join().unwrap())
        });
        if output.status.code() == CHANGED {
            refused += 1;
            continue;
        }
        assert!(output.status.success(), "{output:?}");
        let text = String::from_utf8(server.read(&api).unwrap()).unwrap();
        assert!(text.starts_with("marker-1\n"), "{text}");
        let lines: std::collections::HashSet<&str> = text.lines().collect();
        let lost: Vec<_> = first
            .iter()
            .filter(|line| !lines.contains(format!("L{line}").as_str()))
            .collect();
        assert!(lost.is_empty(), "round {round} lost {lost:?} of {first:?}");
    }
    println!("{refused} of 12 edits refused");
    assert!(refused < 12, "no edit went through");
}

/// A write of the API with `if_version` sees what a mount has not sent too: it is refused.
#[test]
fn an_api_edit_sees_what_a_mount_has_not_sent() {
    let server = Server::start(false);
    let start = || Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"]);
    let (Some(_a), Some(b)) = (start(), start()) else {
        return;
    };
    for round in 0..3 {
        for (method, query) in [
            ("PUT", ""),
            ("POST", "&append=1"),
            ("PATCH", "&mode=384"),
            ("DELETE", ""),
        ] {
            let api = format!("/{method}-{round}");
            assert!(server.put(&format!("{api}&mode=438"), b"one\n"));
            let theirs = b.path().join(&api[1..]);
            eventually("the file", || theirs.exists());
            let mut file = Appender::open(&theirs);
            let seen = version(&theirs);
            file.append("unsent");
            let path = format!("/v1/disks/main/file?path={api}&if_version={seen}{query}");
            assert!(
                server.api(method, &path, None).is_none(),
                "{method} went over an unsent line"
            );
            assert_eq!(server.read(&api).unwrap(), b"one\nunsent\n");
        }
    }
}

/// A mount that does not answer holds an edit up for seconds, not for good: the edit fails with
/// an error that says to try again, what the mount held stays, and later the edit goes through.
#[test]
fn an_edit_gives_up_on_a_mount_that_does_not_answer() {
    let server = Server::start(false);
    let start = || Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"]);
    let (Some(a), Some(b)) = (start(), start()) else {
        return;
    };
    assert!(server.put("/f&mode=438", b"one\n"));
    let (ours, theirs) = (a.path().join("f"), b.path().join("f"));
    for path in [&ours, &theirs] {
        eventually("the file", || path.exists());
    }
    let seen = version(&ours);
    let new = ours.with_extension("new");
    fs::write(&new, "edit\n").unwrap();
    let mut file = Appender::open(&theirs);
    file.append("theirs");
    b.signal(libc::SIGSTOP);
    let began = Instant::now();
    let asked = file_system(&["file-version", shown(&ours)]);
    let replaced = replace(&seen, &new, &ours);
    let took = began.elapsed();
    b.signal(libc::SIGCONT);
    for output in [&asked, &replaced] {
        let said = String::from_utf8_lossy(&output.stderr).to_string();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(said.contains("try again"), "{said}");
    }
    assert!(took < Duration::from_secs(20), "{took:?}");
    eventually("the line of the mount", || {
        server.read("/f").unwrap() == b"one\ntheirs\n"
    });
    assert_eq!(replace(&seen, &new, &ours).status.code(), CHANGED);
    let done = edit(&ours, "edit\n", || {});
    assert!(done.status.success(), "{done:?}");
    assert_eq!(server.read("/f").unwrap(), b"one\ntheirs\nedit\n");
    file.append("after");
}

/// Lines that sit in the writeback cache of another mount's kernel count too: the mount has the
/// kernel write them back before it answers.
#[test]
fn an_edit_keeps_what_another_mounts_kernel_caches() {
    let server = Server::start(false);
    let token = server.token();
    // The first mount is the lone writer, so it gets the kernel's writeback cache.
    let (Some(b), Some(a)) = (
        Mount::start(&server.mounts, &token, &[]),
        Mount::start(&server.mounts, &token, &["--no-writeback-cache"]),
    ) else {
        return;
    };
    for round in 0..3 {
        let name = format!("f-{round}");
        assert!(server.put(&format!("/{name}&mode=438"), b"one\n"));
        let (ours, theirs) = (a.path().join(&name), b.path().join(&name));
        for path in [&ours, &theirs] {
            eventually("the file", || path.exists());
        }
        let mut file = Appender::open(&theirs);
        file.append("cached");
        let done = edit(&ours, "edit\n", || {});
        assert!(done.status.success(), "{done:?}");
        let text = server.read(&format!("/{name}")).unwrap();
        assert_eq!(text, b"one\ncached\nedit\n");
    }
}

/// A mount that was cut off while another edited a file it wrote to is told when it comes back:
/// what it had not sent went with the replaced file, and its fsync says so.
#[test]
fn a_mount_that_was_away_is_told_what_an_edit_dropped() {
    let server = Harness::start(&["--idle-secs", "2"]);
    assert_eq!(server.json("PUT", "/v1/disks/main?mode=511", None).0, 201);
    let token = server.token("main", true);
    let start = || Mount::start(&server.mounts_address(), &token, &["--no-writeback-cache"]);
    let (Some(a), Some(b)) = (start(), start()) else {
        return;
    };
    let body = Some(b"one\n".as_slice());
    assert_eq!(
        server
            .http("PUT", "/v1/disks/main/file?path=/f&mode=438", body, &[])
            .0,
        200
    );
    let (ours, theirs) = (a.path().join("f"), b.path().join("f"));
    for path in [&ours, &theirs] {
        eventually("the file", || path.exists());
    }
    // Keeps the file open, writes a line, and says what fsync answers once it is asked to.
    let script = "import os,sys\nfd=os.open(sys.argv[1],os.O_WRONLY|os.O_APPEND)\nos.write(fd,b'theirs\\n')\nprint('w',flush=True)\nsys.stdin.readline()\ntry:\n os.fsync(fd);print('ok')\nexcept OSError as e: print(e.errno)";
    let mut writer = Command::new("python3")
        .args(["-c", script])
        .arg(&theirs)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut out = writer.stdout.take().unwrap();
    out.read_exact(&mut [0u8; 2]).unwrap();
    b.signal(libc::SIGSTOP);
    std::thread::sleep(Duration::from_secs(8));
    let done = edit(&ours, "edit\n", || {});
    b.signal(libc::SIGCONT);
    assert!(done.status.success(), "{done:?}");
    std::thread::sleep(Duration::from_secs(2));
    writer.stdin.take().unwrap().write_all(b"\n").unwrap();
    let mut said = String::new();
    out.read_to_string(&mut said).unwrap();
    writer.wait().unwrap();
    assert_eq!(said.trim(), libc::EIO.to_string());
    let (_, printed) = b.stop();
    assert!(printed.contains("another writer replaced it"), "{printed}");
}

/// Between a mount's answer that it sent what it held and the commit of the edit, no write to
/// the file returns there: here a third mount takes its time to answer, so the edit waits.
#[test]
fn no_write_returns_while_an_edit_waits_for_its_commit() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main?mode=511", None).0, 201);
    let path = "/v1/disks/main/file?path=/f&mode=438";
    assert_eq!(server.http("PUT", path, Some(b"one\n"), &[]).0, 200);
    let token = server.token("main", true);
    let address = server.mounts_address();
    let Some(mount) = Mount::start(&address, &token, &["--no-writeback-cache"]) else {
        return;
    };
    let (theirs, other) = (mount.path().join("f"), mount.path().join("other"));
    let (ino, ctime_ns) = {
        let seen = version(&theirs);
        let (ino, ctime_ns) = seen.split_once('-').unwrap();
        (ino.parse().unwrap(), ctime_ns.parse().unwrap())
    };
    let mut slow = server.connect(&token, "slow").unwrap();
    let mut editor = server.connect(&token, "editor").unwrap();
    editor.commit(
        vec![common::create(1, "new", 0, file_system::proto::Kind::File)],
        false,
    );
    let mut replace = |id: u64| {
        editor.request(&file_system::proto::Request::Replace {
            id: id,
            seen: 0,
            parent: 1,
            name: b"new".to_vec(),
            new_parent: 1,
            new_name: b"f".to_vec(),
            ino: ino,
            ctime_ns: ctime_ns,
        })
    };
    let (mut file, mut beside) = (Appender::open(&theirs), Appender::open(&other));
    let waits = |answer: file_system::proto::Response| {
        let again = matches!(
            answer,
            file_system::proto::Response::Error {
                code: libc::EAGAIN,
                ..
            }
        );
        assert!(again, "{answer:?}");
    };
    waits(replace(2));
    waits(replace(3));
    std::thread::scope(|scope| {
        let (returned, seen) = std::sync::mpsc::channel();
        scope.spawn(move || {
            file.append("late");
            returned.send(()).unwrap();
        });
        beside.append("another file is not held up");
        let early = seen.recv_timeout(Duration::from_millis(500));
        assert!(early.is_err(), "the write returned before the edit");
        slow.pull(0, false);
        slow.answer_flush();
        let done = replace(4);
        // The mount may have sent the line meanwhile, unanswered: then it refuses the edit.
        match done {
            file_system::proto::Response::Committed { .. } => {}
            file_system::proto::Response::Error { code, .. } => {
                assert_eq!(code, libc::ECANCELED);
                let (_, now) = server.http("GET", "/v1/disks/main/file?path=/f", None, &[]);
                assert_eq!(now, b"one\nlate\n");
            }
            other => panic!("{other:?}"),
        }
        let after = Instant::now();
        seen.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(
            after.elapsed() < Duration::from_secs(1),
            "held for too long"
        );
    });
}
