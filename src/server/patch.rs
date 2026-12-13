//! One file of a checkpoint diff in git's patch format, which `git apply` takes.

use similar::TextDiff;
use std::fmt::Write;

/// A file bigger than this shows as binary, as git shows a binary file.
pub const MAX_TEXT_BYTES: u64 = 64 << 20;
const CONTEXT_LINES: usize = 3;

/// One side of a file in a patch: its path without the leading `/`, its git mode (`100644`,
/// `100755` or `120000`) and its bytes, a symlink's being its target. `None` bytes are a file
/// too big to show.
pub struct Side {
    pub path: String,
    pub mode: u32,
    pub bytes: Option<Vec<u8>>,
}

/// The git mode of an entry with permission bits `mode`: executable when its owner may run it.
pub fn git_mode(symlink: bool, mode: u32) -> u32 {
    match (symlink, mode & 0o100 != 0) {
        (true, _) => 0o120000,
        (false, true) => 0o100755,
        (false, false) => 0o100644,
    }
}

/// The patch of one file that was added (`old` None), removed (`new` None), changed, renamed or
/// had its mode changed. Empty when git would show nothing.
pub fn file_patch(old: Option<&Side>, new: Option<&Side>) -> String {
    let (Some(first), Some(last)) = (old.or(new), new.or(old)) else {
        return String::new();
    };
    let before = old.map_or(Some(&[][..]), |side| side.bytes.as_deref());
    let after = new.map_or(Some(&[][..]), |side| side.bytes.as_deref());
    let same = before.is_some() && before == after;
    let mut head = String::new();
    match (old, new) {
        (Some(old), Some(new)) => {
            if old.mode != new.mode {
                let _ = writeln!(head, "old mode {:o}\nnew mode {:o}", old.mode, new.mode);
            }
            if old.path != new.path {
                if same {
                    head.push_str("similarity index 100%\n");
                }
                let (from, to) = (quoted("", &old.path), quoted("", &new.path));
                let _ = writeln!(head, "rename from {from}\nrename to {to}");
            }
        }
        (None, Some(new)) => {
            let _ = writeln!(head, "new file mode {:o}", new.mode);
        }
        (Some(old), None) => {
            let _ = writeln!(head, "deleted file mode {:o}", old.mode);
        }
        (None, None) => {}
    }
    if same && head.is_empty() {
        return String::new();
    }
    let (a, b) = (quoted("a/", &first.path), quoted("b/", &last.path));
    let mut patch = format!("diff --git {a} {b}\n{head}");
    if same {
        return patch;
    }
    let label = |prefix: &str, side: Option<&Side>| match side {
        Some(side) => quoted(prefix, &side.path),
        None => "/dev/null".to_string(),
    };
    let (from, to) = (label("a/", old), label("b/", new));
    let text = |bytes: &[u8]| match bytes.contains(&0) {
        true => None,
        false => std::str::from_utf8(bytes).ok().map(str::to_string),
    };
    let (Some(before), Some(after)) = (before.and_then(text), after.and_then(text)) else {
        let _ = writeln!(patch, "Binary files {from} and {to} differ");
        return patch;
    };
    let _ = writeln!(patch, "--- {from}\n+++ {to}");
    let diff = TextDiff::from_lines(&before, &after);
    let mut unified = diff.unified_diff();
    unified.context_radius(CONTEXT_LINES);
    for hunk in unified.iter_hunks() {
        let _ = write!(patch, "{hunk}");
    }

    patch
}

/// `prefix` and `path` as git writes a path: in double quotes with C escapes when it holds a
/// quote, a backslash, a control character or a byte outside ASCII.
fn quoted(prefix: &str, path: &str) -> String {
    let whole = format!("{prefix}{path}");
    let plain = |byte: &u8| (0x20..0x7f).contains(byte) && *byte != b'"' && *byte != b'\\';
    if whole.bytes().all(|byte| plain(&byte)) {
        return whole;
    }
    let mut quoted = String::from("\"");
    for byte in whole.bytes() {
        match byte {
            b'"' => quoted.push_str("\\\""),
            b'\\' => quoted.push_str("\\\\"),
            b'\t' => quoted.push_str("\\t"),
            b'\n' => quoted.push_str("\\n"),
            byte if plain(&byte) => quoted.push(byte as char),
            byte => {
                let _ = write!(quoted, "\\{byte:03o}");
            }
        }
    }
    quoted.push('"');

    quoted
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn patches_look_like_git() {
        let old = Side {
            path: "a.txt".to_string(),
            mode: 0o100644,
            bytes: Some(b"one\ntwo\n".to_vec()),
        };
        let new = Side {
            path: "a.txt".to_string(),
            mode: 0o100755,
            bytes: Some(b"one\nthree\n".to_vec()),
        };
        assert_eq!(
            file_patch(Some(&old), Some(&new)),
            "diff --git a/a.txt b/a.txt\nold mode 100644\nnew mode 100755\n--- a/a.txt\n\
             +++ b/a.txt\n@@ -1,2 +1,2 @@\n one\n-two\n+three\n"
        );
        let moved = Side {
            path: "b.txt".to_string(),
            mode: old.mode,
            bytes: old.bytes.clone(),
        };
        assert_eq!(
            file_patch(Some(&old), Some(&moved)),
            "diff --git a/a.txt b/b.txt\nsimilarity index 100%\nrename from a.txt\n\
             rename to b.txt\n"
        );
        assert_eq!(file_patch(Some(&old), Some(&old)), "");
        assert_eq!(quoted("a/", "é \"x\""), "\"a/\\303\\251 \\\"x\\\"\"");
    }
}
