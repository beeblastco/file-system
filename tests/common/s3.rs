//! An S3 endpoint in memory that records the headers of every request, for checking what the
//! server asks of its store. Path style, no auth check, one bucket.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::{Arc, Mutex};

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
    requests: Vec<Recorded>,
}

pub struct FakeS3 {
    pub address: String,
    state: Arc<Mutex<State>>,
}

impl FakeS3 {
    /// The environment a `byeol serve` needs to use this endpoint as `s3://bucket/...`.
    pub fn env(&self) -> Vec<(&'static str, String)> {
        vec![
            ("AWS_ENDPOINT", format!("http://{}", self.address)),
            ("AWS_ALLOW_HTTP", "true".to_string()),
            ("AWS_ACCESS_KEY_ID", "test".to_string()),
            ("AWS_SECRET_ACCESS_KEY", "test".to_string()),
            ("AWS_REGION", "us-east-1".to_string()),
        ]
    }

    pub fn requests(&self) -> Vec<Recorded> {
        self.state.lock().unwrap().requests.clone()
    }

    pub fn start() -> FakeS3 {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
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
        reader.read_exact(&mut body).unwrap();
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
        drop(state);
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
    match method {
        "GET" if query.contains_key("list-type") => {
            let prefix = query.get("prefix").cloned().unwrap_or_default();
            let delimiter = query.get("delimiter").cloned();
            let mut contents = String::new();
            let mut prefixes = std::collections::BTreeSet::new();
            for (name, data) in state.objects.range(prefix.clone()..) {
                let Some(rest) = name.strip_prefix(&prefix) else {
                    break;
                };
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
                    None => ("200 OK", vec![("etag".into(), tag)], data.clone()),
                }
            }
        },
        "PUT" => {
            let current = state.objects.get(key).map(|data| etag(data));
            let refused = match (headers.get("if-none-match"), headers.get("if-match")) {
                (Some(_), _) => current.is_some(),
                (_, Some(wanted)) => current.as_ref() != Some(wanted),
                _ => false,
            };
            if refused {
                return ("412 Precondition Failed", Vec::new(), Vec::new());
            }
            let tag = etag(&body);
            state.objects.insert(key.to_string(), body);
            ("200 OK", vec![("etag".into(), tag)], Vec::new())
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

fn percent_decode(text: &str) -> String {
    url::form_urlencoded::parse(format!("k={}", text.replace('+', "%2B")).as_bytes())
        .next()
        .map(|(_, value)| value.into_owned())
        .unwrap_or_default()
}
