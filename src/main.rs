use file_system::client::{Unreachable, replace};
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // `session exec` holds no secret, and the command it becomes keeps its own limits.
    if !matches!(args.as_slice(), [first, second, ..] if first == "session" && second == "exec") {
        no_core_dumps();
    }
    let program = std::env::args().next().unwrap_or_default();
    let helper = std::path::Path::new(&program)
        .file_name()
        .is_some_and(|name| name == "mount.file-system" || name == "mount.fuse.file-system");
    if !helper && args.first().is_some_and(|command| command == "session") {
        return file_system::client::session::main(&args[1..]);
    }
    let result = match args.first().map(String::as_str) {
        _ if helper => file_system::client::helper::main(&args),
        Some("serve") => file_system::server::main(&args[1..]),
        Some("mount") => file_system::client::main(&args[1..]),
        Some("token") => file_system::proto::token_main(&args[1..]),
        Some("revoke-self") => file_system::client::revoke_self_main(&args[1..]),
        Some("--version" | "version") => {
            println!("file-system {}", file_system::proto::build());
            Ok(())
        }
        Some(
            command @ ("status" | "delegations" | "update-token" | "invalidate" | "speed-test"
            | "prefetch"),
        ) => file_system::client::control::main(command, &args[1..]),
        Some(command @ ("file-version" | "replace")) => replace::main(command, &args[1..]),
        _ => Err(anyhow::anyhow!(
            "usage: file-system serve|mount|session|token|status|delegations|update-token|invalidate|speed-test|prefetch|file-version|replace|revoke-self|--version [options]"
        )),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("file-system: {error:#}");
            match error.is::<replace::Changed>() {
                true => ExitCode::from(replace::Changed::EXIT_CODE),
                false if error.is::<Unreachable>() => ExitCode::from(Unreachable::EXIT_CODE),
                false => ExitCode::FAILURE,
            }
        }
    }
}

/// Keeps secrets out of core dumps and other processes of this user: the process makes none,
/// and is not dumpable, so its memory cannot be attached to or read through /proc.
fn no_core_dumps() {
    let none = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    unsafe {
        libc::setrlimit(libc::RLIMIT_CORE, &none);
        libc::prctl(libc::PR_SET_DUMPABLE, 0, 0, 0, 0);
    }
}
