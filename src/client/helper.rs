//! `mount.file-system`: the helper mount(8) runs for an fstab line or `mount -t file-system`. It
//! turns the `-o` options into `file-system mount` flags, starts that mount in the background with
//! its log in a file, and returns once the disk is mounted, as mount(8) expects of a helper.

use anyhow::{Context, bail};
use std::ffi::CString;
use std::fs::OpenOptions;
use std::io::Read;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::OpenOptionsExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const DEFAULT_CACHE_DIR: &str = "/var/cache/file-system";
/// How long the helper waits for the mount to come up.
const MOUNT_TIMEOUT: Duration = Duration::from_secs(60);
/// Options mount(8) and systemd pass that this FUSE mount has nothing to do with: its mounts are
/// always `nosuid` and `nodev`, and keep atime as relatime does.
const PASSED_OVER: &[&str] = &[
    "_netdev",
    "async",
    "atime",
    "auto",
    "defaults",
    "dev",
    "diratime",
    "exec",
    "lazytime",
    "noatime",
    "noauto",
    "nodev",
    "nodiratime",
    "noexec",
    "nofail",
    "nolazytime",
    "nostrictatime",
    "nosuid",
    "nouser",
    "relatime",
    "rw",
    "strictatime",
    "suid",
    "user",
    "users",
];
const USAGE: &str = "usage: mount.file-system <host:port> <mountpoint> [-sfnv] -o token_file=<path>[,tls][,ca=<pem>][,cache_dir=<dir>]\
                     [,ro][,exclusive[,force]][,xattrs][,connections=<n>][,read_ahead=<n>][,max_cache_bytes=<n>]\
                     [,max_dirty_bytes=<n>][,no_writeback_cache][,disk=<id>,oidc_token_file=<path>|aws_iam][,log=<path>]";

/// Mounts as mount(8) asks: `args` are what follows the program name.
pub fn main(args: &[String]) -> anyhow::Result<()> {
    let (spec, mountpoint, options, flags) = parse_args(args)?;
    let named = |wanted: &str| {
        options
            .iter()
            .flat_map(|list| list.split(','))
            .any(|option| option == wanted)
    };
    if named("remount") {
        return remount(&mountpoint, named("ro"));
    }
    let sloppy = flags.contains('s');
    let mut server = spec.clone();
    let mut cache_dir = PathBuf::from(DEFAULT_CACHE_DIR);
    let mut log = None;
    let mut mount_args: Vec<String> = Vec::new();
    for option in options.iter().flat_map(|list| list.split(',')) {
        let (name, value) = match option.split_once('=') {
            Some((name, value)) => (name, Some(value)),
            None => (option, None),
        };
        let flag = |flag: &str| vec![flag.to_string()];
        let valued = |flag: &str| -> anyhow::Result<Vec<String>> {
            let value = value.with_context(|| format!("-o {name} needs a value"))?;
            Ok(vec![flag.to_string(), value.to_string()])
        };
        let added = match (name, value) {
            ("", _) => Vec::new(),
            ("server", Some(value)) => {
                server = value.to_string();
                Vec::new()
            }
            ("cache_dir", Some(value)) => {
                cache_dir = PathBuf::from(value);
                Vec::new()
            }
            ("log", Some(value)) => {
                log = Some(PathBuf::from(value));
                Vec::new()
            }
            ("token_file", _) => valued("--token-file")?,
            ("ca", _) => valued("--ca")?,
            ("connections", _) => valued("--connections")?,
            ("read_ahead", _) => valued("--read-ahead")?,
            ("max_cache_bytes", _) => valued("--max-cache-bytes")?,
            ("max_dirty_bytes", _) => valued("--max-dirty-bytes")?,
            ("disk", _) => valued("--disk")?,
            ("oidc_token_file", _) => valued("--oidc-token-file")?,
            ("tls", None) => flag("--tls"),
            ("ro" | "read_only", None) => flag("--read-only"),
            ("exclusive", None) => flag("--exclusive"),
            ("force", None) => flag("--force"),
            ("xattrs", None) => flag("--xattrs"),
            ("no_writeback_cache", None) => flag("--no-writeback-cache"),
            ("aws_iam", None) => flag("--aws-iam"),
            (name, _) if PASSED_OVER.contains(&name) || name.starts_with("x-") => Vec::new(),
            (name, _) if name.starts_with("comment") => Vec::new(),
            _ if sloppy => Vec::new(),
            _ => bail!("unknown option {option}\n{USAGE}"),
        };
        mount_args.extend(added);
    }
    if flags.contains('f') {
        return Ok(());
    }
    std::fs::create_dir_all(&cache_dir)
        .with_context(|| format!("making the cache dir {}", cache_dir.display()))?;
    let log = log.unwrap_or_else(|| cache_dir.join(format!("mount{}.log", escape(&mountpoint))));
    let output = OpenOptions::new()
        .create(true)
        .append(true)
        .mode(0o600)
        .open(&log)
        .with_context(|| format!("opening the log {}", log.display()))?;
    let mut command = Command::new(std::env::current_exe()?);
    command
        .args([
            "mount",
            "--server",
            &server,
            "--fsname",
            &spec,
            "--cache-dir",
        ])
        .arg(&cache_dir)
        .args(&mount_args)
        .arg(&mountpoint)
        .env_remove("FILE_SYSTEM_TOKEN")
        .stdin(Stdio::null())
        .stdout(output.try_clone()?)
        .stderr(output)
        .process_group(0);
    let mut child = command.spawn().context("starting file-system mount")?;
    let deadline = Instant::now() + MOUNT_TIMEOUT;
    loop {
        if mounted(&mountpoint, &spec) {
            if flags.contains('v') {
                eprintln!(
                    "mount.file-system: {} mounted, pid {}, log {}",
                    mountpoint.display(),
                    child.id(),
                    log.display()
                );
            }
            return Ok(());
        }
        if let Some(status) = child.try_wait()? {
            bail!(
                "file-system mount ended ({status}) before {} was mounted:\n{}",
                mountpoint.display(),
                tail(&log)
            );
        }
        if Instant::now() > deadline {
            let _ = child.kill();
            bail!(
                "{} was not mounted within {} s:\n{}",
                mountpoint.display(),
                MOUNT_TIMEOUT.as_secs(),
                tail(&log)
            );
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// Changes a mounted disk between read-only and writable, as `mount -o remount,ro` asks; the
/// kernel then refuses writes before they reach the mount.
fn remount(mountpoint: &Path, read_only: bool) -> anyhow::Result<()> {
    let path = CString::new(mountpoint.as_os_str().as_bytes())?;
    let mut flags = libc::MS_REMOUNT | libc::MS_NOSUID | libc::MS_NODEV | libc::MS_NOATIME;
    if read_only {
        flags |= libc::MS_RDONLY;
    }
    let null = std::ptr::null();
    let done = unsafe { libc::mount(null, path.as_ptr(), null, flags, std::ptr::null()) };
    if done != 0 {
        bail!(
            "remounting {}: {}",
            mountpoint.display(),
            std::io::Error::last_os_error()
        );
    }

    Ok(())
}

/// `(spec, mountpoint, -o lists, single-letter flags)` from mount(8)'s helper arguments.
fn parse_args(args: &[String]) -> anyhow::Result<(String, PathBuf, Vec<String>, String)> {
    let mut positional = Vec::new();
    let mut options = Vec::new();
    let mut flags = String::new();
    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "-o" => options.push(rest.next().context("-o needs options")?.clone()),
            "-t" | "-N" => {
                rest.next();
            }
            arg if arg.starts_with("-o") => options.push(arg[2..].to_string()),
            arg if arg.starts_with('-') && arg.len() > 1 => flags.push_str(&arg[1..]),
            arg => positional.push(arg.to_string()),
        }
    }
    let [spec, mountpoint] = positional.as_slice() else {
        bail!("{USAGE}");
    };

    Ok((spec.clone(), PathBuf::from(mountpoint), options, flags))
}

/// A mountpoint as a file name: `/` becomes `-`, as systemd-escape does for paths.
fn escape(mountpoint: &Path) -> String {
    mountpoint
        .to_string_lossy()
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '.' || c == '_' {
                c
            } else {
                '-'
            }
        })
        .collect()
}

/// True once a file-system FUSE mount of `source` sits on `mountpoint`, as /proc/self/mountinfo
/// says: type `fuse.file-system`, or `fuse` when root mounted it without fusermount3.
fn mounted(mountpoint: &Path, source: &str) -> bool {
    let Ok(wanted) = std::fs::canonicalize(mountpoint) else {
        return false;
    };
    let (wanted, source) = (octal(&wanted.to_string_lossy()), octal(source));
    let Ok(info) = std::fs::read_to_string("/proc/self/mountinfo") else {
        return false;
    };

    info.lines().any(|line| {
        let Some((before, after)) = line.split_once(" - ") else {
            return false;
        };
        let mut fields = after.split(' ');
        let (kind, from) = (fields.next(), fields.next());

        before.split(' ').nth(4) == Some(wanted.as_str())
            && matches!(kind, Some("fuse.file-system" | "fuse"))
            && from == Some(source.as_str())
    })
}

/// `text` as mountinfo writes it: space, tab, newline and backslash as octal escapes.
pub fn octal(text: &str) -> String {
    text.replace('\\', "\\134")
        .replace(' ', "\\040")
        .replace('\t', "\\011")
        .replace('\n', "\\012")
}

/// The end of the mount's log, for an error.
fn tail(log: &Path) -> String {
    let mut text = String::new();
    if let Ok(mut file) = std::fs::File::open(log) {
        let _ = file.read_to_string(&mut text);
    }
    let lines: Vec<&str> = text.lines().collect();

    lines[lines.len().saturating_sub(10)..].join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn helper_arguments_split_as_mount_passes_them() {
        let args: Vec<String> = [
            "[::1]:7070",
            "/mnt/data",
            "-n",
            "-o",
            "token_file=/t,tls",
            "-oro",
        ]
        .iter()
        .map(|arg| arg.to_string())
        .collect();
        let (spec, mountpoint, options, flags) = parse_args(&args).unwrap();
        assert_eq!(
            (spec.as_str(), mountpoint, options, flags.as_str()),
            (
                "[::1]:7070",
                PathBuf::from("/mnt/data"),
                vec!["token_file=/t,tls".to_string(), "ro".to_string()],
                "n"
            )
        );
        assert_eq!(escape(Path::new("/mnt/my data")), "-mnt-my-data");
    }
}
