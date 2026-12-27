//! The connections to the server: one for requests, one answer each, and a reconnect when it
//! breaks; and one on which the server tells the mount when to pull.

use crate::identity;
use crate::proto::{
    BAD_FRAME, DISK_GONE, DISK_LISTING, DISK_REPLACED, DISK_TRASHED, Greeting, Ino, Lease, Op,
    Opened, REVOKED_FOR_GOOD, Request, Response, UNKNOWN, Usage, VERSION, WriteMode, read_claims,
    read_frame, read_frame_and, read_response, unix_now, write_frame,
};
use anyhow::{Context, anyhow, bail};
use rustls::pki_types::ServerName;
use std::fs::File;
use std::io::{self, BufReader, ErrorKind, Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::os::fd::AsRawFd;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// How long the mount waits for the server to close the connection after `bye`, or to finish saying why
/// it closes one.
const BYE_WAIT: Duration = Duration::from_secs(2);
const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
const FIRST_BACKOFF: Duration = Duration::from_millis(50);
/// How long the server may be silent while it takes nothing of what it is sent either.
const IO_TIMEOUT: Duration = Duration::from_secs(60);
/// The least time an answer gets, when little is left until its deadline.
const LEAST_WAIT: Duration = Duration::from_secs(1);
/// How often in that time the mount looks whether what it sent still leaves.
const LOOKS: u32 = 12;
const MAX_BACKOFF: Duration = Duration::from_secs(2);
/// How long a request keeps retrying once the mount is going away.
const CLOSING_RETRY: Duration = Duration::from_secs(15);
/// How long the server has to say no before what needs it fails, and that the disk is gone before
/// the mount gives up its changes: a new token may be on its way, and a server that has just started
/// may not know the disk yet.
const NO_FOR_GOOD: Duration = Duration::from_secs(5);
/// The same for a token that expired: whoever replaces it may be waking up with this machine.
const EXPIRED_FOR_GOOD: Duration = Duration::from_secs(30);
/// How often a mount whose server says no asks again.
const ASK_AGAIN: Duration = Duration::from_millis(900);
/// The answers to a `Hello` that stay until someone changes something. Any other, such as a server
/// with too many connections, passes by itself.
const NO: [i32; 8] = [
    DISK_GONE,
    DISK_LISTING,
    DISK_REPLACED,
    DISK_TRASHED,
    REVOKED_FOR_GOOD,
    libc::EACCES,
    libc::ENOENT,
    libc::EPROTO,
];
/// How long before its token expires a mount starts to look for a new one in the token file.
const RENEW_BEFORE: Duration = Duration::from_secs(60);
/// How often it looks once it has started.
const RENEW_POLL: Duration = Duration::from_secs(1);

/// Counters for the line printed at unmount.
#[derive(Default)]
pub struct Stats {
    pub bytes_fetched: AtomicU64,
    pub bytes_shipped: AtomicU64,
    pub cache_hits: AtomicU64,
    pub cache_misses: AtomicU64,
    /// Commits not sent again after a reconnect because the server had already applied them.
    pub commits_not_resent: AtomicU64,
    pub reconnects: AtomicU64,
    pub round_trips: AtomicU64,
    pub wait_micros: AtomicU64,
}

/// What a mount needs to reach its server. A token is only ever sent in `Hello` and `Watch`,
/// never logged.
#[derive(Clone)]
pub struct Target {
    /// A PEM file of certificates to trust for TLS instead of the public web roots.
    pub ca: Option<PathBuf>,
    pub client_id: String,
    /// How the mount asks to write when it first says `Hello`. A reconnect never forces.
    pub mode: WriteMode,
    pub server: String,
    pub tls: bool,
    pub token: TokenSource,
    /// A token given with `file-system update-token`, used instead of `token` from then on. Shared
    /// by the clones of one mount's target.
    pub given: Arc<Mutex<Option<String>>>,
    /// The token the mount uses, for one session as long as the mount lives. Shared like `given`.
    pub session: Arc<Mutex<Session>>,
}

/// The session a mount works under. The server knows its writer by the token's `sub`: under
/// another one it would be a new writer, and lose its lease with what it had not shipped.
#[derive(Default)]
pub struct Session {
    /// The latest token of this session.
    token: Option<String>,
    /// Why the token the source holds now is not used, for the log and `file-system status`.
    refused: Option<String>,
    /// Set while the server refuses the mount, or there is no token to ask it with.
    no: Option<No>,
}

/// The server's no as long as it says nothing else, see `NO`; `EKEYEXPIRED` for an expired token.
struct No {
    asked: Instant,
    code: i32,
    message: String,
    since: Instant,
    /// It was printed that the mount counts on it.
    told: bool,
}

impl No {
    /// True once no later answer can be another.
    fn is_final(&self) -> bool {
        match self.code {
            DISK_REPLACED | REVOKED_FOR_GOOD => true,
            DISK_GONE => self.stands(),
            _ => false,
        }
    }

    /// True once the server said it long enough for programs to hear it. Only an answer counts: one
    /// that went silent after its first no may know better when it is back.
    fn stands(&self) -> bool {
        self.asked.duration_since(self.since)
            >= match self.code {
                DISK_REPLACED | REVOKED_FOR_GOOD => Duration::ZERO,
                libc::EKEYEXPIRED => EXPIRED_FOR_GOOD,
                _ => NO_FOR_GOOD,
            }
    }

    /// What a program gets for what needs the server.
    fn errno(&self) -> i32 {
        match self.code {
            DISK_GONE | DISK_REPLACED | DISK_TRASHED | libc::ENOENT => libc::ENODEV,
            DISK_LISTING => libc::EBUSY,
            _ => libc::EACCES,
        }
    }
}

/// A mount that did not start because no server answered it. Another try may go better.
#[derive(Debug)]
pub struct Unreachable;

impl Unreachable {
    pub const EXIT_CODE: u8 = 5;
}

impl std::fmt::Display for Unreachable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the server cannot be reached")
    }
}

/// The server's no to a `Hello`.
#[derive(Debug)]
struct Refused {
    code: i32,
    message: String,
}

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Refused { code, message } = self;
        write!(f, "the server refused the mount: {message} (errno {code})")
    }
}

impl std::error::Error for Refused {}

/// Where the token comes from. A file is read again on every connect, so whoever writes it can
/// replace an expiring token without a remount.
#[derive(Clone)]
pub enum TokenSource {
    Fixed(String),
    File(PathBuf),
    /// An OIDC ID token in a file, read again on every connect, for a disk that trusts it.
    Oidc {
        disk: String,
        path: PathBuf,
    },
    /// A `GetCallerIdentity` request signed with the AWS keys in the environment on every
    /// connect, for STS in `region`.
    Aws {
        disk: String,
        region: String,
    },
}

/// What the server said in a `Welcome`.
pub struct Welcome {
    pub disk: String,
    /// The seq the disk stands at.
    pub head_seq: u64,
    pub identity: String,
    /// The highest commit id the server applied for this mount.
    pub last_commit: u64,
    pub lease: Lease,
    pub opened: Opened,
    pub usage: Usage,
    /// The disk is immutable now.
    pub frozen: bool,
    pub rules: Vec<String>,
    /// What the server said besides, such as why a writable mount got no write lease.
    pub warning: Option<String>,
}

pub struct Link {
    /// Set when the mount is going away, so retries stop after `CLOSING_RETRY`.
    closing: Arc<AtomicBool>,
    /// The delegations this mount holds or has not released yet. A reconnect asks for them
    /// back.
    delegated: Vec<Ino>,
    give_up_at: Option<Instant>,
    /// The latest seq of the disk that an answer to a commit of this mount showed.
    heard: u64,
    /// The latest seq that any answer showed: what this mount may know of the disk.
    known: u64,
    /// See `take_went_back`.
    went_back: Option<u64>,
    /// One of the mount's extra connections, which only read (`Request::Reader`).
    reader: bool,
    /// The lease this mount works under. A reconnect asks for the whole lease back only while
    /// this says `Whole`, and sets it to `ReadOnly` when the server does not give it back. While
    /// it says `ReadOnly` a reconnect joins as a reader.
    lease: Lease,
    /// When to look in the token file for a token that replaces `token`. None for a fixed token.
    renew_at: Option<Instant>,
    /// The patterns the table keeps to. A reconnect says them.
    rules: Vec<String>,
    /// The seq of the disk that the table of this mount stands at.
    seen: Arc<AtomicU64>,
    stats: Arc<Stats>,
    stream: Option<Box<dyn Stream>>,
    target: Target,
    /// The token the open connection said `Hello` with.
    token: String,
    welcome: Welcome,
}

enum Failure {
    /// The connection broke or the server is not ready: connect again and resend.
    Retry(anyhow::Error),
    Stop(anyhow::Error),
}

trait Stream: Read + Write + Send {
    /// The socket under the stream.
    fn wire(&mut self) -> &mut Wire;
}

impl Stream for Wire {
    fn wire(&mut self) -> &mut Wire {
        self
    }
}

impl Stream for rustls::StreamOwned<rustls::ClientConnection, Wire> {
    fn wire(&mut self) -> &mut Wire {
        &mut self.sock
    }
}

/// A socket on which a call fails once nothing has moved for `wait`: no byte came, and the other side
/// took none of what was sent. So a slow line gets the time it needs for all that the kernel holds.
struct Wire {
    tcp: TcpStream,
    wait: Duration,
}

impl Wire {
    fn new(tcp: TcpStream, wait: Duration) -> io::Result<Wire> {
        let mut wire = Wire {
            tcp: tcp,
            wait: wait,
        };
        wire.set_wait(wait)?;

        Ok(wire)
    }

    fn set_wait(&mut self, wait: Duration) -> io::Result<()> {
        self.wait = wait;
        self.tcp.set_read_timeout(Some(wait / LOOKS))?;

        self.tcp.set_write_timeout(Some(wait / LOOKS))
    }

    /// Makes `call` until it moves bytes, fails, or nothing has moved for `wait`.
    fn moving(&self, mut call: impl FnMut() -> io::Result<usize>) -> io::Result<usize> {
        let (mut moved, mut held) = (Instant::now(), self.held());
        loop {
            let error = match call() {
                Err(error) if error.kind() == ErrorKind::WouldBlock => error,
                done => return done,
            };
            let before = std::mem::replace(&mut held, self.held());
            if held < before {
                moved = Instant::now();
            }
            if moved.elapsed() >= self.wait {
                return Err(error);
            }
        }
    }

    /// The bytes sent that the other side has not taken yet.
    fn held(&self) -> libc::c_int {
        let mut held = 0;
        // SAFETY: the kernel writes one int, for a socket `tcp` keeps open.
        unsafe { libc::ioctl(self.tcp.as_raw_fd(), libc::TIOCOUTQ, &raw mut held) };

        held
    }
}

impl Read for Wire {
    fn read(&mut self, into: &mut [u8]) -> io::Result<usize> {
        self.moving(|| (&self.tcp).read(into))
    }
}

impl Write for Wire {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.moving(|| (&self.tcp).write(bytes))
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Link {
    /// Connects and says `Hello`, or `Reader` for an extra connection that only reads, once, or for
    /// `NO_FOR_GOOD` while the disk lists its bucket. A failure here ends the mount before it starts.
    pub fn connect(
        target: Target,
        stats: Arc<Stats>,
        closing: Arc<AtomicBool>,
        reader: bool,
    ) -> anyhow::Result<Link> {
        let token = target.read_token()?;
        let greet = || {
            let mut stream = open(&target)?;
            let mode = target.mode;
            let welcome = hello(
                &mut stream,
                &target,
                &token,
                None,
                (None, &[]),
                reader,
                (mode, &[]),
            )?;

            Ok((stream, welcome))
        };
        let began = Instant::now();
        let greeted = loop {
            let greeted: anyhow::Result<_> = greet();
            let listing = |error: &anyhow::Error| {
                let refused = error.downcast_ref::<Refused>();

                refused.is_some_and(|refused| refused.code == DISK_LISTING)
            };
            if !greeted.as_ref().is_err_and(listing) || began.elapsed() >= NO_FOR_GOOD {
                break greeted;
            }
            std::thread::sleep(FIRST_BACKOFF);
        };
        let (stream, welcome) = greeted.map_err(|error| match error.is::<Refused>() {
            true => error,
            false => error.context(Unreachable),
        })?;

        Ok(Link {
            closing: closing,
            delegated: Vec::new(),
            give_up_at: None,
            heard: 0,
            known: 0,
            went_back: None,
            reader: reader,
            lease: welcome.lease,
            renew_at: target.renew_at(&token),
            rules: welcome.rules.clone(),
            seen: Arc::default(),
            stats: stats,
            stream: Some(stream),
            target: target,
            token: token,
            welcome: welcome,
        })
    }

    /// Once after the disk went back, as the server's machine stopped before its latest commits were on
    /// its disk: the latest commit of this mount that it kept. Before the mount took this no commit goes
    /// out: it was made on a tree that is gone.
    pub fn take_went_back(&mut self) -> Option<u64> {
        self.went_back.take()
    }

    /// True while the table stands before a seq that an answer to a commit showed.
    pub fn behind(&self) -> bool {
        self.seen() < self.heard
    }

    /// Tells the server the mount is over and waits up to `BYE_WAIT` for it to close the
    /// connection, which it does once it has freed this mount's lease. Best effort.
    pub fn bye(&mut self) {
        if let Some(mut stream) = self.stream.take()
            && write_frame(&mut stream, &Request::Bye).is_ok()
        {
            let _ = stream.wire().set_wait(BYE_WAIT);
            let _ = stream.read(&mut [0u8; 1]);
        }
    }

    /// Sends a request and waits for its answer. When the connection breaks it reconnects with
    /// backoff and sends the same request again, until `deadline` or, with no deadline, forever.
    /// A commit the server applied before the connection broke is not sent again.
    pub fn call(
        &mut self,
        request: &Request,
        deadline: Option<Instant>,
    ) -> anyhow::Result<Response> {
        let mut responses = self.call_many(std::slice::from_ref(request), deadline)?;

        responses.pop().context("the server sent no answer")
    }

    /// Sends several requests in one go and reads their answers in the same order. Only for
    /// requests that are safe to repeat, such as reads.
    pub fn call_many(
        &mut self,
        requests: &[Request],
        deadline: Option<Instant>,
    ) -> anyhow::Result<Vec<Response>> {
        let mut backoff = FIRST_BACKOFF;
        let mut reported = String::new();
        loop {
            let error = match self.attempt(requests, deadline) {
                Ok(responses) => return Ok(responses),
                Err(Failure::Stop(error)) => return Err(error),
                Err(Failure::Retry(error)) => error,
            };
            self.stream = None;
            let now = Instant::now();
            if self.closing.load(Ordering::Relaxed) {
                let give_up_at = *self.give_up_at.get_or_insert(now + CLOSING_RETRY);
                if now >= give_up_at {
                    return Err(error.context("gave up reaching the server"));
                }
            }
            if deadline.is_some_and(|deadline| now >= deadline) {
                return Err(error.context("the server did not answer in time"));
            }
            let message = format!("{error:#}");
            if message != reported {
                eprintln!(
                    "file-system: connection to {} lost, retrying: {message}",
                    self.target.server
                );
                reported = message;
            }
            std::thread::sleep(backoff);
            backoff = (backoff * 2).min(MAX_BACKOFF);
        }
    }

    /// Notes the seq the disk has after a commit of this mount. False when other clients
    /// committed in between: the mount then has to pull before its table stands at that seq.
    pub fn follow(&mut self, seq: u64) -> bool {
        self.heard = self.heard.max(seq);
        let in_step = self.lease == Lease::Whole || seq <= self.seen() + 1;
        if in_step {
            self.seen.fetch_max(seq, Ordering::Relaxed);
        }

        in_step
    }

    /// Refuses a token for another disk or session than this mount's.
    pub fn check_session(&self, token: &str) -> anyhow::Result<()> {
        self.target.check_session(token)
    }

    pub fn delegated(&self) -> &[Ino] {
        &self.delegated
    }

    pub fn lease(&self) -> Lease {
        self.lease
    }

    /// Uses `token` from now on, here and on the notification connection: says `Bye` on the
    /// connection, so the server frees what it held at once, and the next request says `Hello`
    /// with the new token.
    pub fn update_token(&mut self, token: String) {
        self.bye();
        *self
            .target
            .given
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(token);
        self.target.session().no = None;
        self.renew_at = None;
    }

    /// Drops the connection, so the next request says `Hello` again and gets a fresh lease.
    pub fn rejoin(&mut self) {
        self.stream = None;
    }

    /// Notes that the table now stands at `seq`, after a pull or a reload.
    pub fn saw(&mut self, seq: u64) {
        self.seen.store(seq, Ordering::Relaxed);
    }

    pub fn seen(&self) -> u64 {
        self.seen.load(Ordering::Relaxed)
    }

    /// What `file-system status` shows of this link, read without waiting for a request on it.
    pub fn shown(&self) -> (Arc<AtomicU64>, Target) {
        (Arc::clone(&self.seen), self.target.clone())
    }

    /// Notes the delegations this mount holds or has not released yet.
    pub fn set_delegated(&mut self, delegated: Vec<Ino>) {
        self.delegated = delegated;
    }

    pub fn rules(&self) -> &[String] {
        &self.rules
    }

    /// Notes the patterns the table keeps to from now on.
    pub fn set_rules(&mut self, rules: Vec<String>) {
        self.rules = rules;
    }

    pub fn set_lease(&mut self, lease: Lease) {
        self.lease = lease;
    }

    /// The token the connection was opened with.
    pub fn token(&self) -> &str {
        &self.token
    }

    pub fn welcome(&self) -> &Welcome {
        &self.welcome
    }

    /// Connects again, once, when the connection is gone. False while the server is away: a call
    /// would wait for it.
    pub fn reach(&mut self) -> bool {
        let ended = |stream: &mut Box<dyn Stream>| {
            let tcp = &stream.wire().tcp;
            let _ = tcp.set_nonblocking(true);
            let peeked = tcp.peek(&mut [0]);
            let _ = tcp.set_nonblocking(false);

            // The server says nothing unasked but why it ends the connection.
            !peeked.is_err_and(|error| error.kind() == ErrorKind::WouldBlock)
        };
        if let Some(mut stream) = self.stream.take_if(ended) {
            let _ = stream.wire().set_wait(BYE_WAIT);
            let why = match read_answer(&mut stream) {
                Ok(Response::Error { message, .. }) => message,
                Ok(_) => "an answer that nothing asked for".to_string(),
                Err(error) => format!("{error:#}"),
            };
            eprintln!(
                "file-system: connection to {} lost, retrying: {why}",
                self.target.server
            );
        }
        if self.stream.is_some() {
            return true;
        }
        match self.reconnect() {
            Ok(stream) => self.stream = Some(stream),
            Err(Failure::Retry(_)) => return false,
            // A no for good is for the pull to act on.
            Err(Failure::Stop(_)) => {}
        }

        true
    }

    /// One try of `call_many`.
    fn attempt(
        &mut self,
        requests: &[Request],
        deadline: Option<Instant>,
    ) -> Result<Vec<Response>, Failure> {
        if self.stream.is_some() && self.renewal_due() {
            eprintln!(
                "file-system: the token expires soon, reconnecting with the new one from the token file"
            );
            self.stream = None;
        }
        let mut stream = match self.stream.take() {
            Some(stream) => stream,
            None => self.reconnect()?,
        };
        if let [Request::CommitEach { id, ops, short, .. }] = requests
            && *id <= self.welcome.last_commit
        {
            self.known = self.known.max(self.welcome.head_seq);
            self.stream = Some(stream);
            return Ok(vec![unknown(ops, short)]);
        }
        if let [Request::Commit { id, .. } | Request::Replace { id, .. }] = requests
            && *id <= self.welcome.last_commit
        {
            self.known = self.known.max(self.welcome.head_seq);
            self.stream = Some(stream);
            self.stats
                .commits_not_resent
                .fetch_add(1, Ordering::Relaxed);
            return Ok(vec![Response::Committed {
                seq: 0,
                created: Vec::new(),
                delegated: Vec::new(),
                inos: None,
                lost: Vec::new(),
            }]);
        }
        if self.went_back.is_some()
            && let [Request::Commit { .. } | Request::CommitEach { .. } | Request::Replace { .. }] =
                requests
        {
            self.stream = Some(stream);
            return Ok(vec![Response::Error {
                code: libc::ESTALE,
                message: "the server lost its latest commits".to_string(),
            }]);
        }
        let started = Instant::now();
        let left = deadline.map(|deadline| deadline.saturating_duration_since(started));
        let wait = left.map_or(IO_TIMEOUT, |left| left.clamp(LEAST_WAIT, IO_TIMEOUT));
        let _ = stream.wire().set_wait(wait);
        let responses = exchange(&mut stream, requests).map_err(Failure::Retry)?;
        self.stats.round_trips.fetch_add(1, Ordering::Relaxed);
        self.stats
            .wait_micros
            .fetch_add(started.elapsed().as_micros() as u64, Ordering::Relaxed);
        self.stream = Some(stream);
        let shown = responses.iter().filter_map(shown_seq).max();
        self.known = self.known.max(shown.unwrap_or(0));

        Ok(responses)
    }

    /// Connects again with what the token source holds now. A fixed token that has expired
    /// stops the call: nothing can replace it, and the server would refuse it. So does a server
    /// that keeps saying no, which is asked again every `ASK_AGAIN`. One that does not answer is
    /// tried again for as long as the caller waits.
    fn reconnect(&mut self) -> Result<Box<dyn Stream>, Failure> {
        if let Some(refused) = self.target.just_refused() {
            return Err(Failure::Stop(refused.into()));
        }
        let closing = self.closing.load(Ordering::Relaxed);
        let token = self.target.read_token().map_err(|error| {
            if !self.target.renewable() {
                return Failure::Stop(error);
            }
            let refused = Refused {
                code: libc::EKEYEXPIRED,
                message: format!("{error:#}"),
            };
            let error = refused.into();
            self.target.heard(Some(&error));
            self.target.stop_or_retry(error, closing)
        })?;
        self.target
            .session()
            .no
            .take_if(|no| no.code == libc::EKEYEXPIRED);
        let mut stream = open(&self.target).map_err(|error| {
            self.target.heard(Some(&error));
            Failure::Retry(error)
        })?;
        let held = self.lease == Lease::Whole || !self.delegated.is_empty();
        let resume_at = held.then_some(self.seen());
        let mode = match (self.lease, self.target.mode) {
            (Lease::ReadOnly, _) => WriteMode::ReadOnly,
            (_, WriteMode::Force) => WriteMode::Exclusive,
            (_, mode) => mode,
        };
        let welcome = hello(
            &mut stream,
            &self.target,
            &token,
            Some((&self.welcome.identity, self.welcome.opened.run)),
            (resume_at, &self.delegated),
            self.reader,
            (mode, &self.rules),
        );
        self.target.heard(welcome.as_ref().err());
        let welcome = welcome.map_err(|error| self.target.stop_or_retry(error, closing))?;
        if welcome.disk != self.welcome.disk {
            return Err(Failure::Stop(anyhow!(
                "the server now offers disk {}, this mount had {}",
                welcome.disk,
                self.welcome.disk
            )));
        }
        // Nobody writes a frozen disk: the mount asks for its place again when it thaws.
        if !welcome.frozen
            && (welcome.lease == Lease::ReadOnly
                || (self.lease == Lease::Whole && welcome.lease != Lease::Whole))
        {
            self.lease = Lease::ReadOnly;
        }
        (self.welcome.last_commit, self.welcome.head_seq) = (welcome.last_commit, welcome.head_seq);
        if welcome.opened.seq < self.seen().max(self.known) {
            let kept = self.went_back.unwrap_or(u64::MAX);
            self.went_back = Some(kept.min(welcome.last_commit));
            (self.heard, self.known) = (0, 0);
        }
        self.welcome.opened = welcome.opened;
        self.renew_at = self.target.renew_at(&token);
        self.token = token;
        self.stats.reconnects.fetch_add(1, Ordering::Relaxed);

        Ok(stream)
    }

    /// True when the token in use expires soon and the token file holds another valid one.
    /// From `renew_at` on it reads the file once per `RENEW_POLL`.
    fn renewal_due(&mut self) -> bool {
        let now = Instant::now();
        if self.renew_at.is_none_or(|at| now < at) {
            return false;
        }
        if self
            .target
            .read_token()
            .is_ok_and(|token| token != self.token)
        {
            return true;
        }
        self.renew_at = Some(now + RENEW_POLL);

        false
    }
}

impl Drop for Link {
    /// Says `Bye` when the mount ends without saying it, such as when the server refuses `Tree`
    /// after `Hello`, so the server frees the lease at once instead of after the grace. A failed
    /// FUSE mount says it in `main`: a FUSE worker thread may drop the last reference too late.
    fn drop(&mut self) {
        self.bye();
    }
}

impl Target {
    /// Refuses a token for another disk or session than the one this mount works under.
    pub fn check_session(&self, token: &str) -> anyhow::Result<()> {
        let session = self.session();
        let Some(current) = &session.token else {
            return Ok(());
        };
        let (Ok(ours), Ok(theirs)) = (read_claims(current), read_claims(token)) else {
            return Ok(());
        };
        if ours.disk != theirs.disk {
            bail!(
                "the token is for disk {}, this mount has {}",
                theirs.disk,
                ours.disk
            );
        }
        if ours.sub != theirs.sub {
            let name = |sub: &Option<String>| sub.clone().unwrap_or_else(|| "no session".into());
            bail!(
                "the token is for {}, this mount works under {}: unmount and mount again to change it",
                name(&theirs.sub),
                name(&ours.sub)
            );
        }

        Ok(())
    }

    fn session(&self) -> MutexGuard<'_, Session> {
        self.session.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Why the token the source holds is not used: it is for another disk or session.
    pub fn refused_token(&self) -> Option<String> {
        self.session().refused.clone()
    }

    /// Why this session may never write to this disk again, while the server says so.
    pub fn ended(&self) -> Option<String> {
        let session = self.session();
        let no = session.no.as_ref().filter(|no| no.is_final());

        no.map(|no| no.message.clone())
    }

    /// Why the server does not take this mount now, and what a program gets for it. None while it
    /// takes it, does not answer, or has only just said no.
    pub fn refused(&self) -> Option<(i32, String)> {
        let session = self.session();
        let no = session.no.as_ref().filter(|no| no.stands());

        no.map(|no| (no.errno(), no.message.clone()))
    }

    /// True while there is only no token to ask the server with: changes are still taken.
    pub fn expired(&self) -> bool {
        let session = self.session();

        session
            .no
            .as_ref()
            .is_some_and(|no| no.code == libc::EKEYEXPIRED)
    }

    /// True when the disk of this id is not the one this mount had.
    pub fn replaced(&self) -> bool {
        let session = self.session();

        session
            .no
            .as_ref()
            .is_some_and(|no| no.code == DISK_REPLACED)
    }

    /// The no that stands and that the server said a moment ago, so it is not asked again yet.
    fn just_refused(&self) -> Option<Refused> {
        let session = self.session();
        let no = session.no.as_ref()?;

        (no.stands() && no.asked.elapsed() < ASK_AGAIN).then(|| Refused {
            code: no.code,
            message: no.message.clone(),
        })
    }

    /// After a try that failed with `error`: stop when the server's no stands. A mount that is
    /// `closing` waits for no other answer, unless the server may only not know the disk yet.
    fn stop_or_retry(&self, error: anyhow::Error, closing: bool) -> Failure {
        let session = self.session();
        let stops = |no: &No| no.stands() || (closing && no.code != DISK_GONE);
        match error.is::<Refused>() && session.no.as_ref().is_some_and(stops) {
            true => Failure::Stop(error),
            false => Failure::Retry(error),
        }
    }

    /// Notes what the server made of a `Hello`. A connection that broke says nothing new, but a no that
    /// does not stand yet has to stand from the next one on.
    fn heard(&self, error: Option<&anyhow::Error>) {
        let refused = match error.map(|error| error.downcast_ref::<Refused>()) {
            Some(None) => {
                self.session().no.take_if(|no| !no.stands());
                return;
            }
            refused => refused.flatten(),
        };
        let mut session = self.session();
        let before = session.no.take();
        let Some(refused) =
            refused.filter(|no| no.code == libc::EKEYEXPIRED || NO.contains(&no.code))
        else {
            if before.is_some_and(|no| no.told) && error.is_none() {
                eprintln!("file-system: the server takes this mount again");
            }
            return;
        };
        let same = before.as_ref().filter(|no| no.code == refused.code);
        let mut no = No {
            asked: Instant::now(),
            code: refused.code,
            message: refused.message.clone(),
            since: same.map_or_else(Instant::now, |no| no.since),
            told: same.is_some_and(|no| no.told),
        };
        if no.stands() && !no.told {
            no.told = true;
            match no.is_final() {
                true => eprintln!(
                    "file-system: this mount has lost its workspace: {}",
                    no.message
                ),
                false => eprintln!(
                    "file-system: the server refuses this mount, changes not saved yet are kept and tried again: {}",
                    no.message
                ),
            }
        }
        session.no = Some(no);
    }

    /// The token to say `Hello` with. One for another disk or session than the mount's is not
    /// used: the mount keeps the token it has while that lives, and says so once.
    pub fn read_token(&self) -> anyhow::Result<String> {
        let token = self.offered_token()?;
        let checked = self.check_session(&token);
        let mut session = self.session();
        let Err(error) = checked else {
            session.refused = None;
            session.token = Some(token.clone());
            return Ok(token);
        };
        let why = format!("{error:#}");
        if session.refused.as_ref() != Some(&why) {
            eprintln!("file-system: a new mount token is not used: {why}");
            session.refused = Some(why.clone());
        }
        match &session.token {
            Some(kept) if read_claims(kept).is_ok_and(|claims| claims.exp > unix_now()) => {
                Ok(kept.clone())
            }
            _ => bail!("the mount's token has expired and {why}"),
        }
    }

    /// The token given with `file-system update-token`, else the source's. It must not have
    /// expired.
    fn offered_token(&self) -> anyhow::Result<String> {
        let given = self
            .given
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone();
        let Some(token) = given else {
            return self.token.read();
        };
        if read_claims(&token).is_ok_and(|claims| claims.exp <= unix_now()) {
            bail!("the token given with update-token has expired; give a new one");
        }

        Ok(token)
    }

    /// True when a token that cannot be read now may be readable later: it comes from a file.
    pub fn renewable(&self) -> bool {
        let given = self.given.lock().unwrap_or_else(PoisonError::into_inner);

        given.is_none() && !matches!(self.token, TokenSource::Fixed(_))
    }

    /// When to start looking for a token that replaces `token`, see `TokenSource::renew_at`.
    fn renew_at(&self, token: &str) -> Option<Instant> {
        match self.renewable() {
            true => self.token.renew_at(token),
            false => None,
        }
    }
}

impl TokenSource {
    /// The token to say `Hello` with. It must not have expired.
    pub fn read(&self) -> anyhow::Result<String> {
        let path = match self {
            TokenSource::Fixed(token) => {
                if read_claims(token).is_ok_and(|claims| claims.exp <= unix_now()) {
                    bail!(
                        "the mount token in FILE_SYSTEM_TOKEN has expired; mount again with a new one"
                    );
                }
                return Ok(token.clone());
            }
            TokenSource::File(path) => path,
            TokenSource::Oidc { disk, path } => {
                let jwt = std::fs::read_to_string(path)
                    .with_context(|| format!("reading the OIDC token file {}", path.display()))?;
                return Ok(identity::oidc(disk, &jwt));
            }
            TokenSource::Aws { disk, region } => {
                let keys = identity::AwsKeys::from_env()?;
                return identity::aws(disk, &keys, region, unix_now());
            }
        };
        let token = std::fs::read_to_string(path)
            .with_context(|| format!("reading the token file {}", path.display()))?;
        let token = token.trim().to_string();
        let claims = read_claims(&token).with_context(|| {
            format!(
                "the token file {} holds no file-system token",
                path.display()
            )
        })?;
        if claims.exp <= unix_now() {
            bail!("the token in {} has expired", path.display());
        }

        Ok(token)
    }

    /// When to start looking for a token that replaces `token`: `RENEW_BEFORE` before it
    /// expires. None for a fixed token, which nothing can replace.
    fn renew_at(&self, token: &str) -> Option<Instant> {
        if let TokenSource::Fixed(_) = self {
            return None;
        }
        let exp = read_claims(token)
            .ok()
            .map(|claims| claims.exp)
            .or_else(|| identity::expires(token))?;
        let left = exp.saturating_sub(unix_now());

        Some(Instant::now() + Duration::from_secs(left).saturating_sub(RENEW_BEFORE))
    }
}

/// The answer to a `CommitEach` that the server took and whose answer was lost: each change may have
/// been refused.
fn unknown(ops: &[Op], short: &[Ino]) -> Response {
    let written = ops.iter().filter_map(|op| match op {
        Op::Write { ino, .. } | Op::Append { ino, .. } => Some(*ino),
        _ => None,
    });

    Response::CommittedEach {
        seq: 0,
        refused: (0..ops.len() as u32).map(|at| (at, UNKNOWN)).collect(),
        short: short.iter().copied().chain(written).collect(),
        lost: Vec::new(),
    }
}

/// What a refusal of a greeting says to a person: a server of the first protocol revision knows no
/// `Greeting`.
fn explained(code: i32, message: String) -> String {
    match code == libc::EPROTO && message == BAD_FRAME {
        true => format!(
            "the server is older than this file-system {VERSION} and speaks another protocol: upgrade the server"
        ),
        false => message,
    }
}

/// Revokes the session of the token `target` holds, and only that one, for `file-system
/// revoke-self`. Returns the session, or None when the server has no such disk any more.
pub fn revoke_self(target: &Target) -> anyhow::Result<Option<String>> {
    let token = target.read_token()?;
    let mut stream = open(target)?;
    let request = Request::RevokeSelf { token: token };
    write_frame(&mut stream, &Greeting::new(&request))?;
    match read_response(&mut stream)? {
        Response::Revoked { sub } => Ok(Some(sub)),
        Response::Error {
            code: libc::ENOENT | DISK_GONE | DISK_TRASHED,
            ..
        } => Ok(None),
        Response::Error { code, message } => {
            bail!("refused: {} (errno {code})", explained(code, message))
        }
        _ => bail!("the server answered RevokeSelf with something else"),
    }
}

/// Keeps a notification connection to the server while the mount lives and calls `notified`
/// with the `head_seq` and `wanted` of every `Notify`. Reads the token source again on every
/// connect: at once when the token expired, with backoff when the connection broke or was
/// refused. A `Notify` says how things stand, so nothing is lost in between.
pub fn watch(target: &Target, closing: &AtomicBool, notified: impl Fn(u64, bool)) {
    let mut backoff = FIRST_BACKOFF;
    let mut reported = String::new();
    while !closing.load(Ordering::Relaxed) {
        let mut heard = false;
        let ended = listen(target, |head_seq, wanted| {
            heard = true;
            notified(head_seq, wanted);
        });
        if heard {
            backoff = FIRST_BACKOFF;
            reported.clear();
        }
        let Err(error) = ended else {
            continue;
        };
        let message = format!("{error:#}");
        if message != reported && !closing.load(Ordering::Relaxed) {
            eprintln!(
                "file-system: notifications from {} stopped, retrying: {message}",
                target.server
            );
            reported = message;
        }
        std::thread::sleep(backoff);
        backoff = (backoff * 2).min(MAX_BACKOFF);
    }
}

/// The seq of the disk that an answer shows.
fn shown_seq(answer: &Response) -> Option<u64> {
    match answer {
        Response::Committed { seq, .. } | Response::CommittedEach { seq, .. } => Some(*seq),
        Response::Listed { head_seq, .. }
        | Response::Lock { head_seq, .. }
        | Response::Nodes { head_seq, .. }
        | Response::Pulled { head_seq, .. }
        | Response::Tree { head_seq, .. } => Some(*head_seq),
        _ => None,
    }
}

/// Writes every request, then reads one answer for each. The server answers frames in order.
fn exchange(stream: &mut Box<dyn Stream>, requests: &[Request]) -> anyhow::Result<Vec<Response>> {
    if let [request] = requests {
        write_frame(stream, request)?;
    } else {
        let mut frames = Vec::new();
        for request in requests {
            write_frame(&mut frames, request)?;
        }
        stream.write_all(&frames)?;
        stream.flush()?;
    }

    let mut responses = Vec::with_capacity(requests.len());
    for _ in requests {
        responses.push(read_answer(stream)?);
    }

    Ok(responses)
}

/// Reads one answer. An `EKEYEXPIRED` error ends the connection: the server closes it when the token
/// expires.
fn read_answer(stream: &mut Box<dyn Stream>) -> anyhow::Result<Response> {
    match read_response(stream)? {
        Response::Error {
            code: libc::EKEYEXPIRED,
            message,
        } => bail!("the server closed the connection: {message}"),
        response => Ok(response),
    }
}

/// Says `Hello`, or `Reader` with `reader`. `resume_at` asks for the whole lease, or the delegations in `delegated`,
/// back after a lost connection. `mode` is how it asks to write, `rules` what the mount keeps to and
/// `known` the identity and the run of the disk that it knows.
fn hello(
    stream: &mut Box<dyn Stream>,
    target: &Target,
    token: &str,
    known: Option<(&str, Ino)>,
    (resume_at, delegated): (Option<u64>, &[Ino]),
    reader: bool,
    (mode, rules): (WriteMode, &[String]),
) -> anyhow::Result<Welcome> {
    let request = match reader {
        true => Request::Reader {
            token: token.to_string(),
            client_id: target.client_id.clone(),
            identity: known.map(|(identity, _)| identity.to_string()),
        },
        false => Request::Hello {
            token: token.to_string(),
            client_id: target.client_id.clone(),
            identity: known.map(|(identity, _)| identity.to_string()),
            resume_at: resume_at,
            delegated: delegated.to_vec(),
            mode: mode,
            rules: rules.to_vec(),
            run: known.map_or(0, |(_, run)| run),
        },
    };
    write_frame(stream, &Greeting::new(&request))?;
    let (answer, warning) = read_frame_and::<Response, String>(stream)?;
    if let Some(warning) = &warning {
        eprintln!("file-system: warning: {warning}");
    }
    match answer {
        Response::Welcome {
            disk,
            identity,
            lease,
            head_seq,
            last_commit,
            opened,
            usage,
            frozen,
            rules,
            ..
        } => Ok(Welcome {
            disk: disk,
            head_seq: head_seq,
            identity: identity,
            last_commit: last_commit,
            lease: lease,
            opened: opened,
            usage: usage,
            frozen: frozen,
            rules: rules,
            warning: warning,
        }),
        Response::Error { code, message } => bail!(Refused {
            code: code,
            message: explained(code, message),
        }),
        _ => bail!("the server answered Hello with something else"),
    }
}

/// One notification connection, from `Watch` until it ends. Ok when the server ended it
/// because the token expired.
fn listen(target: &Target, mut notified: impl FnMut(u64, bool)) -> anyhow::Result<()> {
    let token = target.read_token()?;
    let mut stream = open(target)?;
    let request = Request::Watch {
        token: token,
        client_id: target.client_id.clone(),
    };
    write_frame(&mut stream, &Greeting::new(&request))?;
    loop {
        match read_frame(&mut stream)? {
            Response::Notify { head_seq, wanted } => notified(head_seq, wanted),
            Response::Error {
                code: libc::EKEYEXPIRED,
                ..
            } => return Ok(()),
            Response::Error { code, message } => {
                bail!(
                    "the server ended notifications: {} (errno {code})",
                    explained(code, message)
                )
            }
            _ => bail!("the server sent something other than Notify"),
        }
    }
}

fn open(target: &Target) -> anyhow::Result<Box<dyn Stream>> {
    let mut last_error = anyhow!("{} resolves to no address", target.server);
    for address in target
        .server
        .to_socket_addrs()
        .with_context(|| format!("resolving {}", target.server))?
    {
        match TcpStream::connect_timeout(&address, CONNECT_TIMEOUT) {
            Ok(tcp) => {
                tcp.set_nodelay(true)?;
                let wire = Wire::new(tcp, IO_TIMEOUT)?;
                if !target.tls {
                    return Ok(Box::new(wire));
                }

                return Ok(Box::new(tls(target, wire)?));
            }
            Err(error) => last_error = anyhow!(error).context(format!("connecting to {address}")),
        }
    }

    Err(last_error)
}

/// The certificates the system trusts (`SSL_CERT_FILE` and `SSL_CERT_DIR` when set), or the
/// ones built in when the system has none.
fn system_roots() -> rustls::RootCertStore {
    let mut roots = rustls::RootCertStore::empty();
    let found = rustls_native_certs::load_native_certs();
    let (added, _) = roots.add_parsable_certificates(found.certs);
    if added == 0 {
        roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
    }

    roots
}

#[allow(deprecated)]
fn tls(
    target: &Target,
    wire: Wire,
) -> anyhow::Result<rustls::StreamOwned<rustls::ClientConnection, Wire>> {
    let mut roots = system_roots();
    if let Some(path) = &target.ca {
        roots = rustls::RootCertStore::empty();
        let file = File::open(path).with_context(|| format!("opening --ca {}", path.display()))?;
        for found in rustls_pemfile::certs(&mut BufReader::new(file)) {
            roots
                .add(found.context("reading --ca")?)
                .context("bad certificate in --ca")?;
        }
        if roots.is_empty() {
            bail!("--ca {} holds no certificate", path.display());
        }
    }
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let config = rustls::ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()?
        .with_root_certificates(roots)
        .with_no_client_auth();
    let host = target
        .server
        .rsplit_once(':')
        .map_or(target.server.as_str(), |(host, _)| host);
    let host = host.trim_start_matches('[').trim_end_matches(']');
    let name = ServerName::try_from(host.to_string()).context("bad server name for TLS")?;
    let connection = rustls::ClientConnection::new(Arc::new(config), name)?;

    Ok(rustls::StreamOwned::new(connection, wire))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn target() -> Target {
        Target {
            ca: None,
            client_id: "c".to_string(),
            mode: WriteMode::Auto,
            server: "nowhere:1".to_string(),
            tls: false,
            token: TokenSource::Fixed(String::new()),
            given: Arc::default(),
            session: Arc::default(),
        }
    }

    fn refused(code: i32) -> anyhow::Error {
        anyhow!(Refused {
            code: code,
            message: "no".to_string()
        })
    }

    /// One "no such disk" is not believed: only when the server has said it for `NO_FOR_GOOD`
    /// with nothing else in between. A revoked session is believed at once. A disk in the trash is
    /// refused after a while too, and never for good.
    #[test]
    fn a_disk_is_gone_only_when_the_server_keeps_saying_so() {
        let target = target();
        let long_ago = |target: &Target| {
            let mut session = target.session.lock().unwrap();
            let no = session.no.as_mut().unwrap();
            no.since -= NO_FOR_GOOD;
            no.asked -= NO_FOR_GOOD;
        };
        target.heard(Some(&refused(DISK_GONE)));
        assert_eq!(target.ended(), None);
        assert_eq!(target.refused(), None);
        long_ago(&target);
        assert_eq!(target.ended(), None, "it said so once, long ago");
        // An admission takes it back.
        target.heard(None);
        target.heard(Some(&refused(DISK_GONE)));
        assert_eq!(target.ended(), None, "the server knew the disk in between");
        long_ago(&target);
        target.heard(Some(&anyhow!("broken pipe")));
        target.heard(Some(&refused(DISK_GONE)));
        assert_eq!(target.ended(), None, "nobody was asked in between");
        long_ago(&target);
        target.heard(Some(&refused(DISK_GONE)));
        target.heard(Some(&anyhow!("broken pipe")));
        assert!(target.ended().is_some() && !target.replaced());

        let target = self::target();
        target.heard(Some(&refused(REVOKED_FOR_GOOD)));
        assert!(target.ended().is_some());

        let target = self::target();
        target.heard(Some(&refused(DISK_TRASHED)));
        assert_eq!(target.refused(), None);
        long_ago(&target);
        assert_eq!(target.refused(), None);
        target.heard(Some(&refused(DISK_TRASHED)));
        assert_eq!(target.refused(), Some((libc::ENODEV, "no".to_string())));
        assert_eq!(target.ended(), None);
        target.heard(Some(&refused(libc::EBUSY)));
        assert_eq!(target.refused(), None, "a busy server refuses nobody");
    }
}
