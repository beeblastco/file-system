//! Edits through a mount that must not lose another writer's change: `byeol file-version` and
//! `byeol replace`, against the file API, other mounts and this mount's own unshipped changes.

mod support;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use std::time::{Duration, Instant};
use support::{Mount, Server};

/// What `byeol replace` exits with when the file changed since the version.
const CHANGED: Option<i32> = Some(3);

fn byeol(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_byeol"))
        .args(args)
        .output()
        .unwrap()
}

fn shown(path: &Path) -> &str {
    path.to_str().unwrap()
}

fn version(file: &Path) -> String {
    let output = byeol(&["file-version", shown(file)]);
    let said = String::from_utf8_lossy(&output.stderr).to_string();
    assert!(output.status.success(), "file-version: {said}");

    String::from_utf8(output.stdout).unwrap().trim().to_string()
}

fn replace(version: &str, new: &Path, file: &Path) -> Output {
    byeol(&["replace", "--if-version", version, shown(new), shown(file)])
}

/// Starts an edit of `file` as an edit tool does: takes its version, reads it, and writes the
/// new content, the old with `added` at its end, beside it. `between` then runs before the edit
/// is put in place. Returns what `byeol replace` answered.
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
    let cases: [(&str, &dyn Fn(), Option<&[u8]>); 4] = [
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
    let output = byeol(&["file-version", shown(&plain)]);
    assert_eq!(output.status.code(), Some(1));
    let said = String::from_utf8_lossy(&output.stderr).to_string();
    assert!(said.contains("not on a byeol mount"), "{said}");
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
