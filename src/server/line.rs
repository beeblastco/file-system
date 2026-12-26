//! The way to the store and to customers' buckets: an HTTP client that gives a request up when it stands
//! still, however long it takes otherwise, and what each disk knows of its own uploads.

use bytes::Bytes;
use hyper::body::{Body, Frame, SizeHint};
use object_store::ClientOptions;
use object_store::client::{
    ClientConfigKey, HttpClient, HttpConnector, HttpError, HttpErrorKind, HttpRequest,
    HttpRequestBody, HttpResponse, HttpResponseBody, HttpService,
};
use std::error::Error;
use std::pin::Pin;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::task::{Context, Poll, ready};
use std::time::{Duration, Instant};

/// What the kernel may take of a request before any of it went out. So nothing is known of a line until
/// more than this is gone.
const BUFFERED: u64 = 4 << 20;
const CONNECT_TIMEOUT: Duration = Duration::from_secs(5);
/// A line that takes less than this in a second counts as none.
const SLOWEST: u64 = 128 << 10;
/// A body goes to the kernel in pieces of this size, so that it shows when they stop.
const STEP: usize = 64 << 10;

tokio::task_local! {
    /// The line that the request of this task goes over, when it is an upload that counts there.
    pub static LINE: Arc<Line>;
}

/// How the uploads of one disk are doing.
pub struct Line {
    disk: String,
    state: Mutex<Progress>,
}

#[derive(Default)]
struct Progress {
    /// Until when a request is taken to be moving while nothing shows it.
    believed: Option<Instant>,
    /// The latest upload failed, and none got further since.
    failed: bool,
    /// How far the current upload got at best. One that starts again has to get past it to count: a store
    /// that refuses every upload at its end takes nothing.
    furthest: u64,
    /// When an upload last got further for sure.
    moved: Option<Instant>,
    /// Since when no upload has ended well, while there is something to upload.
    since: Option<Instant>,
    /// The log says that it takes nothing.
    told: bool,
}

/// Makes the client of the store that `--store` names, with what the environment says of proxies and of
/// certificates.
#[derive(Debug)]
pub struct Connector;

/// A client whose requests end when nothing of them has moved for `stall`.
#[derive(Debug)]
pub struct Steady(pub reqwest::Client);

/// When a request is given up, put off by every piece of it that is taken.
struct Pace {
    line: Option<Arc<Line>>,
    size: u64,
    until: Mutex<Instant>,
}

/// The body of a request in pieces of `STEP`.
struct Upload {
    body: HttpRequestBody,
    held: Bytes,
    pace: Arc<Pace>,
    taken: u64,
}

/// The body of an answer, which ends in an error when no piece of it comes for `stall`.
struct Download {
    body: reqwest::Body,
    ends: Pin<Box<tokio::time::Sleep>>,
    waits: bool,
}

/// Why a request was given up.
#[derive(Debug)]
struct Stalled;

impl std::fmt::Display for Stalled {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "nothing moved for {} s", stall().as_secs())
    }
}

impl Error for Stalled {}

impl Line {
    pub fn new(disk: &str) -> Line {
        Line {
            disk: disk.to_string(),
            state: Mutex::new(Progress::default()),
        }
    }

    /// An upload of `size` bytes begins. It gets the time that the slowest line needs for what the kernel
    /// takes at once, unless the one before it failed.
    pub fn begins(&self, size: u64) {
        let mut state = self.lock();
        let now = Instant::now();
        state.since.get_or_insert(now);
        if !state.failed {
            state.believed = Some(now + patience(size));
        }
    }

    /// An upload failed, or cannot be tried.
    pub fn failed(&self) {
        let mut state = self.lock();
        state.believed = None;
        state.failed = true;
        let behind = state.since.get_or_insert_with(Instant::now).elapsed();
        if behind >= stall() && !state.told {
            state.told = true;
            eprintln!(
                "file-system: disk {}: the store has taken nothing for {} s: what is written meanwhile is in the data dir alone",
                self.disk,
                behind.as_secs()
            );
        }
    }

    /// The first `taken` bytes of the upload went out.
    fn moves(&self, taken: u64) {
        let mut state = self.lock();
        if taken <= state.furthest.max(BUFFERED) {
            return;
        }
        let now = Instant::now();
        state.believed = Some(now + patience(BUFFERED));
        state.failed = false;
        state.furthest = taken;
        state.moved = Some(now);
    }

    /// The store has what was sent.
    pub fn took(&self) {
        let mut state = self.lock();
        if state.told {
            eprintln!(
                "file-system: disk {}: the store takes data again after {} s",
                self.disk,
                state.since.map_or(0, |since| since.elapsed().as_secs())
            );
        }
        *state = Progress {
            moved: Some(Instant::now()),
            ..Progress::default()
        };
    }

    /// For how long no upload has ended well while there was something to upload.
    pub fn behind(&self) -> Duration {
        self.lock()
            .since
            .map_or(Duration::ZERO, |since| since.elapsed())
    }

    /// When one who waits for the store since `from` gives up, as things are now.
    pub fn patient_until(&self, from: Instant) -> Instant {
        let state = self.lock();
        let heard = state.moved.map_or(from, |moved| moved.max(from));

        state
            .believed
            .map_or(heard + stall(), |believed| believed.max(heard + stall()))
    }

    fn lock(&self) -> MutexGuard<'_, Progress> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

impl HttpConnector for Connector {
    fn connect(&self, options: &ClientOptions) -> object_store::Result<HttpClient> {
        let failed = |error: reqwest::Error| object_store::Error::Generic {
            store: "store",
            source: Box::new(error),
        };
        let says = |key| options.get_config_value(&key);
        let is = |key| {
            let value = says(key).unwrap_or_default().to_lowercase();
            ["1", "true", "on", "yes", "y"].contains(&value.as_str())
        };
        let mut builder = client()
            .danger_accept_invalid_certs(is(ClientConfigKey::AllowInvalidCertificates))
            .https_only(!is(ClientConfigKey::AllowHttp));
        if let Some(proxy) = says(ClientConfigKey::ProxyUrl) {
            let excludes = says(ClientConfigKey::ProxyExcludes).unwrap_or_default();
            let excludes = reqwest::NoProxy::from_string(&excludes);
            let proxy = reqwest::Proxy::all(proxy).map_err(failed)?;
            builder = builder.proxy(proxy.no_proxy(excludes));
        }
        if let Some(pem) = says(ClientConfigKey::ProxyCaCertificate) {
            let certificate = reqwest::Certificate::from_pem(pem.as_bytes()).map_err(failed)?;
            builder = builder.tls_certs_merge([certificate]);
        }

        Ok(HttpClient::new(Steady(builder.build().map_err(failed)?)))
    }
}

#[async_trait::async_trait]
impl HttpService for Steady {
    async fn call(&self, request: HttpRequest) -> Result<HttpResponse, HttpError> {
        let (parts, body) = request.into_parts();
        let url = parts.uri.to_string();
        let url = url
            .parse()
            .map_err(|error: url::ParseError| HttpError::new(HttpErrorKind::Unknown, error))?;
        let size = body.content_length() as u64;
        let pace = Arc::new(Pace {
            line: LINE.try_with(Arc::clone).ok(),
            size: size,
            until: Mutex::new(Instant::now() + patience(size.min(STEP as u64))),
        });
        let mut asked = reqwest::Request::new(parts.method, url);
        *asked.headers_mut() = parts.headers;
        *asked.body_mut() = Some(match body.as_bytes() {
            Some(whole) if whole.len() <= STEP => whole.clone().into(),
            _ => reqwest::Body::wrap(Upload {
                body: body,
                held: Bytes::new(),
                pace: Arc::clone(&pace),
                taken: 0,
            }),
        });
        let sending = self.0.execute(asked);
        tokio::pin!(sending);
        let answer = loop {
            let until = pace.until();
            tokio::select! {
                answer = &mut sending => break answer.map_err(http_error),
                () = tokio::time::sleep_until(until.into()) => {
                    if pace.until() <= Instant::now() {
                        break Err(HttpError::new(HttpErrorKind::Timeout, Stalled));
                    }
                }
            }
        };
        let is_well = |answer: &reqwest::Response| answer.status().is_success();
        let is_lost = size > 0 && !answer.as_ref().is_ok_and(is_well);
        if let Some(line) = pace.line.as_ref().filter(|_| is_lost) {
            line.failed();
        }
        let answer: hyper::Response<reqwest::Body> = answer?.into();
        let (parts, body) = answer.into_parts();
        let body = HttpResponseBody::new(Download {
            body: body,
            ends: Box::pin(tokio::time::sleep(stall())),
            waits: false,
        });

        Ok(HttpResponse::from_parts(parts, body))
    }
}

impl Pace {
    fn until(&self) -> Instant {
        *self.until.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// `taken` bytes of the body are with the kernel now.
    fn went(&self, taken: u64) {
        let more = match taken < self.size {
            true => stall(),
            false => patience(self.size),
        };
        *self.until.lock().unwrap_or_else(PoisonError::into_inner) = Instant::now() + more;
        if let Some(line) = &self.line {
            line.moves(taken);
        }
    }
}

impl Body for Upload {
    type Data = Bytes;
    type Error = HttpError;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        context: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, HttpError>>> {
        while self.held.is_empty() {
            match ready!(Pin::new(&mut self.body).poll_frame(context)) {
                Some(Ok(frame)) => self.held = frame.into_data().unwrap_or_default(),
                ended => return Poll::Ready(ended),
            }
        }
        let step = self.held.len().min(STEP);
        let piece = self.held.split_to(step);
        self.taken += step as u64;
        self.pace.went(self.taken);

        Poll::Ready(Some(Ok(Frame::data(piece))))
    }

    fn is_end_stream(&self) -> bool {
        self.taken == self.pace.size
    }

    fn size_hint(&self) -> SizeHint {
        SizeHint::with_exact(self.pace.size - self.taken)
    }
}

impl Body for Download {
    type Data = Bytes;
    type Error = HttpError;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        context: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, HttpError>>> {
        if let Poll::Ready(frame) = Pin::new(&mut self.body).poll_frame(context) {
            self.waits = false;
            return Poll::Ready(frame.map(|frame| frame.map_err(http_error)));
        }
        if !std::mem::replace(&mut self.waits, true) {
            self.ends
                .as_mut()
                .reset(tokio::time::Instant::now() + stall());
        }
        ready!(self.ends.as_mut().poll(context));

        Poll::Ready(Some(Err(HttpError::new(HttpErrorKind::Timeout, Stalled))))
    }

    fn is_end_stream(&self) -> bool {
        self.body.is_end_stream()
    }

    fn size_hint(&self) -> SizeHint {
        self.body.size_hint()
    }
}

/// What every client of a store or bucket has in common. The kernel ends a connection whose data nobody
/// takes, also what is no longer in the server's hands.
pub fn client() -> reqwest::ClientBuilder {
    let builder = reqwest::Client::builder()
        .connect_timeout(CONNECT_TIMEOUT)
        .http1_only()
        .user_agent(concat!("file-system/", env!("CARGO_PKG_VERSION")));
    #[cfg(target_os = "linux")]
    let builder = builder.tcp_user_timeout(stall());

    builder
}

/// How long nothing may move before a request is given up. The `short-stall` test hook makes it 5 s.
pub fn stall() -> Duration {
    static STALL: OnceLock<Duration> = OnceLock::new();

    *STALL.get_or_init(|| Duration::from_secs(if super::fault("short-stall") { 5 } else { 30 }))
}

/// How long the last `size` bytes of a body may take until the answer: at most `BUFFERED` of them have
/// yet to go out.
fn patience(size: u64) -> Duration {
    stall() + Duration::from_secs(size.min(BUFFERED).div_ceil(SLOWEST))
}

/// `error` as object_store's own client gives it, which decides whether a request is sent again.
fn http_error(error: reqwest::Error) -> HttpError {
    let refined = || {
        let mut source = error.source();
        while let Some(cause) = source {
            if let Some(cause) = cause.downcast_ref::<hyper::Error>() {
                if cause.is_closed()
                    || cause.is_incomplete_message()
                    || cause.is_body_write_aborted()
                {
                    return HttpErrorKind::Request;
                }
                if cause.is_timeout() {
                    return HttpErrorKind::Timeout;
                }
            }
            if let Some(cause) = cause.downcast_ref::<std::io::Error>() {
                use std::io::ErrorKind;
                match cause.kind() {
                    ErrorKind::TimedOut => return HttpErrorKind::Timeout,
                    ErrorKind::ConnectionAborted
                    | ErrorKind::ConnectionReset
                    | ErrorKind::BrokenPipe
                    | ErrorKind::UnexpectedEof => return HttpErrorKind::Interrupted,
                    _ => {}
                }
            }
            source = cause.source();
        }

        HttpErrorKind::Unknown
    };
    let kind = match () {
        () if error.is_timeout() => HttpErrorKind::Timeout,
        () if error.is_connect() => HttpErrorKind::Connect,
        () if error.is_decode() => HttpErrorKind::Decode,
        () => refined(),
    };

    HttpError::new(kind, error.without_url())
}
