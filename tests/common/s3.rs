//! An S3 endpoint in memory that records the headers of every request, for checking what the
//! server asks of its store. Path style, no auth check, one bucket.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsRawFd;
use std::sync::{Arc, Mutex};
use std::time::Duration;

const LAST_MODIFIED: &str = "Wed, 01 Jan 2025 00:00:00 GMT";
const LAST_MODIFIED_ISO: &str = "2025-01-01T00:00:00.000Z";

/// One request as the endpoint saw it: method, object key and lowercased headers.
#[derive(Clone, Debug)]
pub struct Recorded {
    pub method: String,
    pub key: String,
    pub headers: BTreeMap<String, String>,
}

#[derive(Default)]
struct State {
    objects: BTreeMap<String, Vec<u8>>,
    /// What the objects say they are. One that said nothing is not in here.
    types: BTreeMap<String, String>,
    requests: Vec<Recorded>,
    delay: Duration,
    /// How many bytes of requests it takes in a second.
    rate: Option<usize>,
    /// It takes no more of a body after this many bytes, and no body at all when it has more already.
    halt: Option<usize>,
    meddler: Option<Meddler>,
    parts: BTreeMap<String, BTreeMap<u32, Vec<u8>>>,
    refuses_conditions: bool,
    refuses_deletes: bool,
    refuses_puts: bool,
    denies: Denies,
    scope: Option<Scope>,
    sealed: BTreeSet<String>,
}

/// What the endpoint answers 403: a look for a key that is `missing`, a listing that goes on after a
/// key (`lookups`) and one of everything from the start (`listings`).
#[derive(Clone, Copy, Default)]
pub struct Denies {
    pub missing: bool,
    pub lookups: bool,
    pub listings: bool,
}

/// Another tool that puts `body` at `key` just before a write to it by `method`: after whatever look the
/// server took.
struct Meddler {
    method: &'static str,
    key: String,
    body: Vec<u8>,
}

/// Keys that may use only what lies below `prefix`. S3 answers them 403 for the rest, and with
/// `by_name` off, when they may list only `prefix` itself, for a key that is not there too.
struct Scope {
    prefix: String,
    by_name: bool,
}

pub struct FakeS3 {
    pub address: String,
    state: Arc<Mutex<State>>,
}

impl FakeS3 {
    /// The environment a `file-system serve` needs to use this endpoint as `s3://bucket/...`.
    pub fn env(&self) -> Vec<(&'static str, String)> {
        vec![
            ("AWS_ENDPOINT", format!("http://{}", self.address)),
            ("AWS_ALLOW_HTTP", "true".to_string()),
            ("AWS_ACCESS_KEY_ID", "test".to_string()),
            ("AWS_SECRET_ACCESS_KEY", "test".to_string()),
            ("AWS_REGION", "us-east-1".to_string()),
        ]
    }

    /// From now on the endpoint refuses what `denies` says, below any scope.
    pub fn deny(&self, denies: Denies) {
        self.state.lock().unwrap().denies = denies;
    }

    /// Every object, by its key.
    pub fn objects(&self) -> BTreeMap<String, Vec<u8>> {
        self.state.lock().unwrap().objects.clone()
    }

    /// What the object `key` says it is.
    pub fn content_type(&self, key: &str) -> Option<String> {
        self.state.lock().unwrap().types.get(key).cloned()
    }

    /// Has the object `key` say that it is `content_type`.
    pub fn set_type(&self, key: &str, content_type: &str) {
        let types = &mut self.state.lock().unwrap().types;
        types.insert(key.to_string(), content_type.to_string());
    }

    /// The object `key` as it is, whatever the keys may do.
    pub fn object(&self, key: &str) -> Option<Vec<u8>> {
        self.state.lock().unwrap().objects.get(key).cloned()
    }

    /// Puts `body` at `key`, or removes it with None, whatever the keys may do.
    pub fn set(&self, key: &str, body: Option<&[u8]>) {
        let objects = &mut self.state.lock().unwrap().objects;
        match body {
            Some(body) => objects.insert(key.to_string(), body.to_vec()),
            None => objects.remove(key),
        };
    }

    /// Puts `body` at `key`, which the listing shows and no key may read.
    pub fn seal(&self, key: &str, body: &[u8]) {
        self.set(key, Some(body));
        self.state.lock().unwrap().sealed.insert(key.to_string());
    }

    /// From now on the keys may use only what lies below `prefix`, see `Scope`.
    pub fn scope(&self, prefix: &str, by_name: bool) {
        self.state.lock().unwrap().scope = Some(Scope {
            prefix: prefix.to_string(),
            by_name: by_name,
        });
    }

    /// From now on every answer takes `delay`, as one of a bucket far away does.
    pub fn delay(&self, delay: Duration) {
        self.state.lock().unwrap().delay = delay;
    }

    /// From now on the line to the endpoint takes `rate` bytes in a second, over each connection.
    pub fn throttle(&self, rate: usize) {
        self.state.lock().unwrap().rate = Some(rate);
    }

    /// From now on the endpoint stops reading a request's body after `bytes`, until `go_on`.
    pub fn stand_still(&self, bytes: usize) {
        self.state.lock().unwrap().halt = Some(bytes);
    }

    pub fn go_on(&self) {
        self.state.lock().unwrap().halt = None;
    }

    /// Another tool puts `body` at `key` just before the next write to it by `method`: a PUT or a copy, a
    /// DELETE, or the POST that ends an upload in parts.
    pub fn meddle(&self, method: &'static str, key: &str, body: &[u8]) {
        self.state.lock().unwrap().meddler = Some(Meddler {
            method: method,
            key: key.to_string(),
            body: body.to_vec(),
        });
    }

    /// From now on the endpoint answers 501 to a write on a condition, as some stores do.
    pub fn refuse_conditions(&self) {
        self.state.lock().unwrap().refuses_conditions = true;
    }

    /// Whether the endpoint answers every DELETE with 503.
    pub fn refuse_deletes(&self, refuse: bool) {
        self.state.lock().unwrap().refuses_deletes = refuse;
    }

    /// Whether the endpoint answers every PUT with 503 once it has its body.
    pub fn refuse_puts(&self, refuse: bool) {
        self.state.lock().unwrap().refuses_puts = refuse;
    }

    pub fn requests(&self) -> Vec<Recorded> {
        self.state.lock().unwrap().requests.clone()
    }

    pub fn start() -> FakeS3 {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        take_little(&listener);
        let address = listener.local_addr().unwrap().to_string();
        let state = Arc::new(Mutex::new(State::default()));
        let shared = Arc::clone(&state);
        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let state = Arc::clone(&shared);
                std::thread::spawn(move || serve(stream, &state));
            }
        });

        FakeS3 {
            address: address,
            state: state,
        }
    }
}

/// Has the kernel hold little of what the endpoint has not read yet, so that a sender notices when it reads
/// slowly.
fn take_little(listener: &TcpListener) {
    let bytes: libc::c_int = 128 << 10;
    let size = std::mem::size_of::<libc::c_int>() as libc::socklen_t;
    let at = std::ptr::from_ref(&bytes).cast();
    // SAFETY: `at` points at an int that outlives the call, and `size` is its size.
    let set = unsafe {
        let (level, name) = (libc::SOL_SOCKET, libc::SO_RCVBUF);
        libc::setsockopt(listener.as_raw_fd(), level, name, at, size)
    };
    assert_eq!(set, 0);
}

fn serve(stream: TcpStream, state: &Mutex<State>) {
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut writer = stream;
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line).unwrap_or(0) == 0 {
            return;
        }
        let mut parts = line.split_whitespace();
        let (Some(method), Some(target)) = (parts.next(), parts.next()) else {
            return;
        };
        let mut headers = BTreeMap::new();
        loop {
            let mut header = String::new();
            reader.read_line(&mut header).unwrap();
            let header = header.trim_end();
            if header.is_empty() {
                break;
            }
            if let Some((name, value)) = header.split_once(':') {
                headers.insert(name.trim().to_lowercase(), value.trim().to_string());
            }
        }
        let length: usize = headers
            .get("content-length")
            .map_or(0, |length| length.parse().unwrap());
        let mut body = vec![0u8; length];
        for (at, piece) in body.chunks_mut(32 << 10).enumerate() {
            while matches!(state.lock().unwrap().halt, Some(bytes) if at * (32 << 10) >= bytes) {
                std::thread::sleep(Duration::from_millis(20));
            }
            let rate = state.lock().unwrap().rate;
            if reader.read_exact(piece).is_err() {
                return;
            }
            if let Some(rate) = rate {
                std::thread::sleep(Duration::from_secs_f64(piece.len() as f64 / rate as f64));
            }
        }
        let url = url::Url::parse(&format!("http://fake{target}")).unwrap();
        let path = url.path().trim_start_matches('/');
        let key = path.split_once('/').map_or("", |(_, key)| key).to_string();
        let key = percent_decode(&key);
        let query: BTreeMap<String, String> = url.query_pairs().into_owned().collect();
        let mut state = state.lock().unwrap();
        state.requests.push(Recorded {
            method: method.to_string(),
            key: key.clone(),
            headers: headers.clone(),
        });
        let (status, extra, out) = answer(&mut state, method, &key, &query, &headers, body);
        let delay = state.delay;
        drop(state);
        std::thread::sleep(delay);
        let mut head = format!(
            "HTTP/1.1 {status}\r\ncontent-length: {}\r\nlast-modified: {LAST_MODIFIED}\r\n",
            out.len()
        );
        for (name, value) in extra {
            head.push_str(&format!("{name}: {value}\r\n"));
        }
        head.push_str("\r\n");
        let body = if method == "HEAD" { &[][..] } else { &out[..] };
        if writer.write_all(head.as_bytes()).is_err() || writer.write_all(body).is_err() {
            return;
        }
    }
}

/// Status line, extra headers and body for one request.
fn answer(
    state: &mut State,
    method: &str,
    key: &str,
    query: &BTreeMap<String, String>,
    headers: &BTreeMap<String, String>,
    body: Vec<u8>,
) -> (&'static str, Vec<(String, String)>, Vec<u8>) {
    let etag = |data: &[u8]| format!("\"{:x}-{}\"", crc32fast::hash(data), data.len());
    let denied = state.scope.as_ref().is_some_and(|scope| {
        let read = matches!(method, "GET" | "HEAD");
        match query.get("prefix") {
            Some(prefix) if scope.by_name => !prefix.starts_with(&scope.prefix),
            Some(prefix) => *prefix != scope.prefix,
            None if query.contains_key("delete") => false,
            None if !key.starts_with(&scope.prefix) => true,
            None => read && !scope.by_name && !state.objects.contains_key(key),
        }
    });
    let looks = matches!(method, "GET" | "HEAD") && !query.contains_key("list-type");
    let refused = match query.contains_key("start-after") {
        _ if looks && state.objects.contains_key(key) => state.sealed.contains(key),
        _ if looks => state.denies.missing,
        true => state.denies.lookups,
        false => {
            let whole = query.contains_key("list-type") && !query.contains_key("delimiter");
            whole && state.denies.listings
        }
    };
    if denied || refused {
        let body = b"<Error><Code>AccessDenied</Code></Error>".to_vec();
        return ("403 Forbidden", Vec::new(), body);
    }
    let writes = match method {
        "PUT" => !query.contains_key("partNumber"),
        "POST" => query.contains_key("uploadId"),
        "DELETE" => !query.contains_key("uploadId"),
        _ => false,
    };
    let comes = |meddler: &mut Meddler| writes && meddler.method == method && meddler.key == key;
    if let Some(meddler) = state.meddler.take_if(comes) {
        state.objects.insert(meddler.key, meddler.body);
    }
    if (method == "PUT" && state.refuses_puts) || (method == "DELETE" && state.refuses_deletes) {
        return ("503 Slow Down", Vec::new(), Vec::new());
    }
    if writes {
        let current = state.objects.get(key).map(|data| etag(data));
        let unmet = match (headers.get("if-none-match"), headers.get("if-match")) {
            (None, None) => false,
            _ if state.refuses_conditions => {
                return ("501 Not Implemented", Vec::new(), Vec::new());
            }
            (Some(_), _) => current.is_some(),
            (_, wanted) => current.as_ref() != wanted,
        };
        if unmet {
            return ("412 Precondition Failed", Vec::new(), Vec::new());
        }
    }
    match method {
        "GET" if query.contains_key("list-type") => {
            let prefix = query.get("prefix").cloned().unwrap_or_default();
            let delimiter = query.get("delimiter").cloned();
            let after = query.get("start-after").cloned().unwrap_or_default();
            let mut contents = String::new();
            let mut prefixes = BTreeSet::new();
            for (name, data) in state.objects.range(prefix.clone()..) {
                let Some(rest) = name.strip_prefix(&prefix) else {
                    break;
                };
                if *name <= after {
                    continue;
                }
                match delimiter.as_deref().and_then(|d| rest.find(d)) {
                    Some(at) => {
                        prefixes.insert(format!("{prefix}{}", &rest[..=at]));
                    }
                    None => contents.push_str(&format!(
                        "<Contents><Key>{name}</Key><LastModified>{LAST_MODIFIED_ISO}</LastModified><ETag>{}</ETag><Size>{}</Size></Contents>",
                        etag(data),
                        data.len()
                    )),
                }
            }
            let common: String = prefixes
                .iter()
                .map(|prefix| format!("<CommonPrefixes><Prefix>{prefix}</Prefix></CommonPrefixes>"))
                .collect();
            let xml = format!(
                "<?xml version=\"1.0\" encoding=\"UTF-8\"?><ListBucketResult><IsTruncated>false</IsTruncated>{contents}{common}</ListBucketResult>"
            );
            ("200 OK", Vec::new(), xml.into_bytes())
        }
        "GET" | "HEAD" => match state.objects.get(key) {
            None => (
                "404 Not Found",
                Vec::new(),
                b"<Error><Code>NoSuchKey</Code></Error>".to_vec(),
            ),
            Some(data) => {
                let tag = etag(data);
                if headers.get("if-match").is_some_and(|wanted| *wanted != tag) {
                    return ("412 Precondition Failed", Vec::new(), Vec::new());
                }
                match headers
                    .get("range")
                    .and_then(|range| range.strip_prefix("bytes="))
                {
                    Some(range) => {
                        let (start, end) = range.split_once('-').unwrap();
                        let start: usize = start.parse().unwrap();
                        let end = end
                            .parse::<usize>()
                            .map_or(data.len(), |end| (end + 1).min(data.len()));
                        let range = format!("bytes {start}-{}/{}", end - 1, data.len());
                        let slice = data[start..end].to_vec();
                        let extra = vec![("etag".into(), tag), ("content-range".into(), range)];
                        ("206 Partial Content", extra, slice)
                    }
                    None => {
                        let says = state.types.get(key).cloned();
                        let says = says.unwrap_or_else(|| "binary/octet-stream".to_string());
                        let extra = vec![("etag".into(), tag), ("content-type".into(), says)];
                        ("200 OK", extra, data.clone())
                    }
                }
            }
        },
        "PUT" if query.contains_key("partNumber") => {
            assert!(
                !headers.contains_key("if-match") && !headers.contains_key("if-none-match"),
                "a part takes no condition"
            );
            let parts = state.parts.get_mut(&query["uploadId"]).unwrap();
            let tag = etag(&body);
            parts.insert(query["partNumber"].parse().unwrap(), body);
            ("200 OK", vec![("etag".into(), tag)], Vec::new())
        }
        "POST" if query.contains_key("uploads") => {
            let id = format!("upload-{}", state.parts.len());
            state.parts.insert(id.clone(), BTreeMap::new());
            note_type(state, key, headers.get("content-type").cloned());
            let xml = format!(
                "<InitiateMultipartUploadResult><Bucket>bucket</Bucket><Key>{key}</Key><UploadId>{id}</UploadId></InitiateMultipartUploadResult>"
            );
            ("200 OK", Vec::new(), xml.into_bytes())
        }
        "POST" if query.contains_key("uploadId") => {
            let parts = std::mem::take(state.parts.get_mut(&query["uploadId"]).unwrap());
            let whole: Vec<u8> = parts.into_values().flatten().collect();
            let tag = etag(&whole);
            state.objects.insert(key.to_string(), whole);
            let xml = format!(
                "<CompleteMultipartUploadResult><Bucket>bucket</Bucket><Key>{key}</Key><ETag>{tag}</ETag></CompleteMultipartUploadResult>"
            );
            ("200 OK", Vec::new(), xml.into_bytes())
        }
        "DELETE" if query.contains_key("uploadId") => ("204 No Content", Vec::new(), Vec::new()),
        "PUT" => {
            let source = headers.get("x-amz-copy-source").map(|source| {
                let source = percent_decode(source.trim_start_matches('/'));
                let (_, key) = source.split_once('/').unwrap();

                state.objects[key].clone()
            });
            let copied = source.is_some();
            let says = match headers.get("x-amz-copy-source") {
                Some(source) => {
                    let source = percent_decode(source.trim_start_matches('/'));
                    state.types.get(source.split_once('/').unwrap().1).cloned()
                }
                None => headers.get("content-type").cloned(),
            };
            note_type(state, key, says);
            let body = source.unwrap_or(body);
            let tag = etag(&body);
            state.objects.insert(key.to_string(), body);
            let answer = match copied {
                true => format!("<CopyObjectResult><ETag>{tag}</ETag></CopyObjectResult>"),
                false => String::new(),
            };
            ("200 OK", vec![("etag".into(), tag)], answer.into_bytes())
        }
        "POST" if query.contains_key("delete") => {
            let body = String::from_utf8_lossy(&body);
            let mut deleted = String::new();
            for part in body.split("<Key>").skip(1) {
                let key = part.split("</Key>").next().unwrap_or_default();
                state.objects.remove(key);
                deleted.push_str(&format!("<Deleted><Key>{key}</Key></Deleted>"));
            }
            let xml = format!(
                "<?xml version=\"1.0\" encoding=\"UTF-8\"?><DeleteResult>{deleted}</DeleteResult>"
            );
            ("200 OK", Vec::new(), xml.into_bytes())
        }
        "DELETE" => {
            state.objects.remove(key);
            ("204 No Content", Vec::new(), Vec::new())
        }
        _ => ("501 Not Implemented", Vec::new(), Vec::new()),
    }
}

fn note_type(state: &mut State, key: &str, says: Option<String>) {
    match says {
        Some(says) => state.types.insert(key.to_string(), says),
        None => state.types.remove(key),
    };
}

fn percent_decode(text: &str) -> String {
    url::form_urlencoded::parse(format!("k={}", text.replace('+', "%2B")).as_bytes())
        .next()
        .map(|(_, value)| value.into_owned())
        .unwrap_or_default()
}
