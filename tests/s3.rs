//! The S3-compatible endpoint (`--s3-listen`) against the real server, signed with SigV4 as an
//! AWS SDK signs: objects, listings, multipart, copies, keys per disk and how writes meet mounts,
//! quotas, exclude prefixes and checkpoints. `tests/s3/aws-cli.sh` runs the AWS CLI and a FUSE
//! mount against it.

mod common;

use common::{Harness, free_address, write};
use file_system::proto::{Kind, ROOT_INO};
use hmac::{Hmac, Mac};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::io::Read;
use std::time::Duration;

/// What the request is signed with: an access key id and its secret.
struct Key {
    id: String,
    secret: String,
}

/// A started server with S3 on its own port.
struct S3 {
    server: Harness,
    address: String,
}

/// An S3 answer: status, headers and body.
struct Answer {
    status: u16,
    headers: Vec<(String, String)>,
    body: Vec<u8>,
}

impl Answer {
    fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(key, _)| key.eq_ignore_ascii_case(name))
            .map(|(_, value)| value.as_str())
    }

    fn text(&self) -> String {
        String::from_utf8_lossy(&self.body).into_owned()
    }
}

impl S3 {
    /// A server with an S3 port, picked again when the one picked was taken meanwhile.
    fn start() -> S3 {
        S3::start_with(&[])
    }

    fn start_with(extra: &[&str]) -> S3 {
        for _ in 0..5 {
            let address = free_address();
            let mut args = vec!["--s3-listen", &address];
            args.extend_from_slice(extra);
            if let Some(server) = Harness::try_start(&args) {
                return S3 {
                    server: server,
                    address: address,
                };
            }
        }

        panic!("no free port for the S3 endpoint")
    }

    fn disk(&self, id: &str) {
        let (status, body) = self.server.json("PUT", &format!("/v1/disks/{id}"), None);
        assert_eq!(status, 201, "{body}");
    }

    fn key(&self, disk: &str, body: serde_json::Value) -> Key {
        let (status, made) =
            self.server
                .json("POST", &format!("/v1/disks/{disk}/s3-keys"), Some(body));
        assert_eq!(status, 200, "{made}");

        Key {
            id: made["access_key_id"].as_str().unwrap().to_string(),
            secret: made["secret_access_key"].as_str().unwrap().to_string(),
        }
    }

    /// One signed request. `path` is `/bucket/key`, already URI-encoded.
    fn call(
        &self,
        key: &Key,
        method: &str,
        path: &str,
        query: &[(&str, &str)],
        headers: &[(&str, &str)],
        body: &[u8],
    ) -> Answer {
        let payload = hex(&Sha256::digest(body));
        let request = self.signed(key, method, path, query, headers, &payload);

        answer(request.send_bytes(body))
    }

    /// `body` as an SDK streams it: in one chunk with `trailer` after it, and without a content-length.
    fn stream(
        &self,
        key: &Key,
        path: &str,
        query: &[(&str, &str)],
        body: &[u8],
        (names, name, value): (&str, &str, &str),
    ) -> Answer {
        let length = body.len().to_string();
        let headers = [
            ("content-encoding", "aws-chunked"),
            ("x-amz-decoded-content-length", length.as_str()),
            ("x-amz-trailer", names),
        ];
        let payload = "STREAMING-UNSIGNED-PAYLOAD-TRAILER";
        let request = self.signed(key, "PUT", path, query, &headers, payload);
        let head = format!("{:x}\r\n", body.len());
        let end = format!("\r\n0\r\n{name}:{value}\r\n\r\n");

        answer(request.send(head.as_bytes().chain(body).chain(end.as_bytes())))
    }

    /// A signed request that waits for its body, whose hash the signature gives as `payload`.
    fn signed(
        &self,
        key: &Key,
        method: &str,
        path: &str,
        query: &[(&str, &str)],
        headers: &[(&str, &str)],
        payload: &str,
    ) -> ureq::Request {
        let date = amz_date();
        let mut signed: Vec<(String, String)> = vec![
            ("host".to_string(), self.address.clone()),
            ("x-amz-content-sha256".to_string(), payload.to_string()),
            ("x-amz-date".to_string(), date.clone()),
        ];
        for (name, value) in headers {
            signed.push((name.to_ascii_lowercase(), value.to_string()));
        }
        signed.sort();
        let names: Vec<&str> = signed.iter().map(|(name, _)| name.as_str()).collect();
        let canonical_headers: String = signed
            .iter()
            .map(|(name, value)| format!("{name}:{}\n", value.trim()))
            .collect();
        let canonical = format!(
            "{method}\n{path}\n{}\n{canonical_headers}\n{}\n{payload}",
            canonical_query(query),
            names.join(";")
        );
        let scope = format!("{}/us-east-1/s3/aws4_request", &date[..8]);
        let signature = sign(&key.secret, &date, &canonical);
        let authorization = format!(
            "AWS4-HMAC-SHA256 Credential={}/{scope}, SignedHeaders={}, Signature={signature}",
            key.id,
            names.join(";")
        );
        let mut url = format!("http://{}{path}", self.address);
        if !query.is_empty() {
            url = format!("{url}?{}", canonical_query(query));
        }
        let mut request = ureq::request(method, &url)
            .set("Authorization", &authorization)
            .set("x-amz-content-sha256", payload)
            .set("x-amz-date", &date);
        for (name, value) in headers {
            request = request.set(name, value);
        }

        request
    }

    /// A presigned URL for `method` on `path`, valid for `expires` seconds.
    fn presign(&self, key: &Key, method: &str, path: &str, expires: u64) -> String {
        let date = amz_date();
        let credential = format!("{}/{}/us-east-1/s3/aws4_request", key.id, &date[..8]);
        let expires = expires.to_string();
        let query = [
            ("X-Amz-Algorithm", "AWS4-HMAC-SHA256"),
            ("X-Amz-Credential", credential.as_str()),
            ("X-Amz-Date", date.as_str()),
            ("X-Amz-Expires", expires.as_str()),
            ("X-Amz-SignedHeaders", "host"),
        ];
        let canonical = format!(
            "{method}\n{path}\n{}\nhost:{}\n\nhost\nUNSIGNED-PAYLOAD",
            canonical_query(&query),
            self.address
        );
        let signature = sign(&key.secret, &date, &canonical);

        format!(
            "http://{}{path}?{}&X-Amz-Signature={signature}",
            self.address,
            canonical_query(&query)
        )
    }

    fn get(&self, key: &Key, path: &str) -> Answer {
        self.call(key, "GET", path, &[], &[], b"")
    }

    fn put(&self, key: &Key, path: &str, body: &[u8]) -> Answer {
        self.call(key, "PUT", path, &[], &[], body)
    }
}

#[test]
fn objects_round_trip_with_ranges_conditions_and_copies() {
    let s3 = S3::start();
    s3.disk("one");
    let key = s3.key("one", json!({}));
    let put = s3.call(
        &key,
        "PUT",
        "/one/docs/a.txt",
        &[],
        &[("x-file-system-mode", "600"), ("x-file-system-uid", "1000")],
        b"hello world",
    );
    assert_eq!(put.status, 200, "{}", put.text());
    let etag = put.header("etag").unwrap().to_string();
    let (_, listing) = s3.server.json("GET", "/v1/disks/one/files?path=docs", None);
    assert_eq!(listing["files"][0]["mode"], 0o600);
    assert_eq!(listing["files"][0]["uid"], 1000);
    let got = s3.get(&key, "/one/docs/a.txt");
    assert_eq!((got.status, got.text()), (200, "hello world".to_string()));
    assert_eq!(got.header("etag"), Some(etag.as_str()));
    assert_eq!(got.header("content-type"), Some("text/plain"));
    let range = s3.call(
        &key,
        "GET",
        "/one/docs/a.txt",
        &[],
        &[("range", "bytes=6-")],
        b"",
    );
    assert_eq!((range.status, range.text()), (206, "world".to_string()));
    assert_eq!(range.header("content-range"), Some("bytes 6-10/11"));
    let past = s3.call(
        &key,
        "GET",
        "/one/docs/a.txt",
        &[],
        &[("range", "bytes=50-")],
        b"",
    );
    assert_eq!(past.status, 416);
    let same = s3.call(
        &key,
        "GET",
        "/one/docs/a.txt",
        &[],
        &[("if-none-match", &etag)],
        b"",
    );
    assert_eq!(same.status, 304);
    let other = s3.call(
        &key,
        "GET",
        "/one/docs/a.txt",
        &[],
        &[("if-match", "\"1-1\"")],
        b"",
    );
    assert_eq!(other.status, 412);
    let head = s3.call(&key, "HEAD", "/one/docs/a.txt", &[], &[], b"");
    assert_eq!(
        (head.status, head.header("content-length")),
        (200, Some("11"))
    );
    let create_only = s3.call(
        &key,
        "PUT",
        "/one/docs/a.txt",
        &[],
        &[("if-none-match", "*")],
        b"x",
    );
    assert_eq!(create_only.status, 412);
    let missing = s3.get(&key, "/one/docs/nope.txt");
    assert!(missing.status == 404 && missing.text().contains("NoSuchKey"));

    let copied = s3.call(
        &key,
        "PUT",
        "/one/copy/b.txt",
        &[],
        &[("x-amz-copy-source", "/one/docs/a.txt")],
        b"",
    );
    assert_eq!(copied.status, 200, "{}", copied.text());
    assert_eq!(s3.get(&key, "/one/copy/b.txt").text(), "hello world");
    assert_eq!(s3.put(&key, "/one/empty/", b"").status, 200);
    assert_eq!(
        s3.get(&key, "/one/empty/").header("content-type"),
        Some("application/x-directory")
    );
    assert_eq!(s3.put(&key, "/one/.file-system/x", b"no").status, 403);
    assert_eq!(s3.put(&key, "/one/a//b", b"no").status, 400);

    let deleted = s3.call(&key, "DELETE", "/one/copy/b.txt", &[], &[], b"");
    assert_eq!(deleted.status, 204);
    assert_eq!(
        s3.call(&key, "DELETE", "/one/copy/b.txt", &[], &[], b"")
            .status,
        204
    );
    assert_eq!(s3.get(&key, "/one/copy/b.txt").status, 404);
    assert_eq!(
        s3.call(&key, "DELETE", "/one/docs/", &[], &[], b"").status,
        400
    );
    assert_eq!(
        s3.call(&key, "DELETE", "/one/empty/", &[], &[], b"").status,
        204
    );
}

#[test]
fn listings_page_in_key_order_with_prefix_and_delimiter() {
    let s3 = S3::start();
    s3.disk("d1");
    let key = s3.key("d1", json!({}));
    for path in ["a-b", "a/x", "a/y/z", "b", "c d+e"] {
        let encoded = path.replace(' ', "%20").replace('+', "%2B");
        assert_eq!(
            s3.put(&key, &format!("/d1/{encoded}"), path.as_bytes())
                .status,
            200
        );
    }
    assert_eq!(s3.put(&key, "/d1/gone/f", b"f").status, 200);
    assert_eq!(
        s3.call(&key, "DELETE", "/d1/gone/f", &[], &[], b"").status,
        204
    );
    let list = |query: &[(&str, &str)]| {
        let answer = s3.call(&key, "GET", "/d1", query, &[], b"");
        assert_eq!(answer.status, 200, "{}", answer.text());
        answer.text()
    };
    let all = list(&[("list-type", "2")]);
    assert_eq!(
        tags(&all, "Key"),
        vec!["a-b", "a/x", "a/y/z", "b", "c d+e"],
        "{all}"
    );
    let top = list(&[("list-type", "2"), ("delimiter", "/")]);
    assert_eq!(tags(&top, "Key"), vec!["a-b", "b", "c d+e"]);
    assert_eq!(common_prefixes(&top), vec!["a/"]);
    let under = list(&[("list-type", "2"), ("delimiter", "/"), ("prefix", "a/")]);
    assert_eq!(tags(&under, "Key"), vec!["a/x"]);
    assert_eq!(common_prefixes(&under), vec!["a/y/"]);
    let mut keys = Vec::new();
    let mut token: Option<String> = None;
    loop {
        let mut query = vec![("list-type", "2"), ("max-keys", "2")];
        if let Some(token) = &token {
            query.push(("continuation-token", token.as_str()));
        }
        let page = list(&query);
        keys.extend(tags(&page, "Key"));
        match tags(&page, "NextContinuationToken").first() {
            Some(next) => token = Some(next.clone()),
            None => break,
        }
    }
    assert_eq!(keys, vec!["a-b", "a/x", "a/y/z", "b", "c d+e"]);
    let encoded = list(&[
        ("list-type", "2"),
        ("encoding-type", "url"),
        ("prefix", "c"),
    ]);
    assert_eq!(tags(&encoded, "Key"), vec!["c%20d%2Be"]);
    let removed = s3.call(
        &key,
        "POST",
        "/d1",
        &[("delete", "")],
        &[],
        b"<Delete><Object><Key>a-b</Key></Object><Object><Key>nope</Key></Object><Object><Key>a/</Key></Object></Delete>",
    );
    assert_eq!(removed.status, 200, "{}", removed.text());
    assert_eq!(tags(&removed.text(), "Key"), vec!["a-b", "nope", "a/"]);
    assert_eq!(tags(&removed.text(), "Code"), vec!["InvalidRequest"]);
}

#[test]
fn multipart_and_large_puts_land_whole() {
    let s3 = S3::start();
    s3.disk("d1");
    let key = s3.key("d1", json!({}));
    let created = s3.call(
        &key,
        "POST",
        "/d1/big/m.bin",
        &[("uploads", "")],
        &[("x-file-system-mode", "640")],
        b"",
    );
    assert_eq!(created.status, 200, "{}", created.text());
    let upload = tags(&created.text(), "UploadId").remove(0);
    let first: Vec<u8> = (0..5 << 20).map(|i: u32| (i % 251) as u8).collect();
    let mut etags = Vec::new();
    for (number, body) in [("1", &first[..]), ("2", b"tail".as_slice())] {
        let part = s3.call(
            &key,
            "PUT",
            "/d1/big/m.bin",
            &[("partNumber", number), ("uploadId", &upload)],
            &[],
            body,
        );
        assert_eq!(part.status, 200, "{}", part.text());
        etags.push(part.header("etag").unwrap().to_string());
    }
    let parts = s3.call(
        &key,
        "GET",
        "/d1/big/m.bin",
        &[("uploadId", &upload)],
        &[],
        b"",
    );
    assert_eq!(tags(&parts.text(), "PartNumber"), vec!["1", "2"]);
    let uploads = s3.call(&key, "GET", "/d1", &[("uploads", "")], &[], b"");
    assert_eq!(tags(&uploads.text(), "UploadId"), vec![upload.clone()]);
    let listed = s3.call(&key, "GET", "/d1", &[("list-type", "2")], &[], b"");
    assert!(!listed.text().contains(".file-system"), "{}", listed.text());
    let complete = format!(
        "<CompleteMultipartUpload><Part><PartNumber>1</PartNumber><ETag>{}</ETag></Part><Part><PartNumber>2</PartNumber><ETag>{}</ETag></Part></CompleteMultipartUpload>",
        etags[0], etags[1]
    );
    let done = s3.call(
        &key,
        "POST",
        "/d1/big/m.bin",
        &[("uploadId", &upload)],
        &[],
        complete.as_bytes(),
    );
    assert_eq!(done.status, 200, "{}", done.text());
    let got = s3.get(&key, "/d1/big/m.bin");
    assert_eq!(got.body.len(), first.len() + 4);
    assert!(got.body.starts_with(&first) && got.body.ends_with(b"tail"));
    let (_, listing) = s3.server.json("GET", "/v1/disks/d1/files?path=big", None);
    assert_eq!(listing["files"][0]["mode"], 0o640);
    let again = s3.call(
        &key,
        "POST",
        "/d1/big/m.bin",
        &[("uploadId", &upload)],
        &[],
        complete.as_bytes(),
    );
    assert!(again.text().contains("NoSuchUpload"), "{}", again.text());

    let small = s3.call(&key, "POST", "/d1/s.bin", &[("uploads", "")], &[], b"");
    let small_id = tags(&small.text(), "UploadId").remove(0);
    let mut small_etags = Vec::new();
    for number in ["1", "2"] {
        let part = s3.call(
            &key,
            "PUT",
            "/d1/s.bin",
            &[("partNumber", number), ("uploadId", &small_id)],
            &[],
            b"tiny",
        );
        small_etags.push(part.header("etag").unwrap().to_string());
    }
    let too_small = format!(
        "<CompleteMultipartUpload><Part><PartNumber>1</PartNumber><ETag>{}</ETag></Part><Part><PartNumber>2</PartNumber><ETag>{}</ETag></Part></CompleteMultipartUpload>",
        small_etags[0], small_etags[1]
    );
    let refused = s3.call(
        &key,
        "POST",
        "/d1/s.bin",
        &[("uploadId", &small_id)],
        &[],
        too_small.as_bytes(),
    );
    assert!(
        refused.text().contains("EntityTooSmall"),
        "{}",
        refused.text()
    );
    let aborted = s3.call(
        &key,
        "DELETE",
        "/d1/s.bin",
        &[("uploadId", &small_id)],
        &[],
        b"",
    );
    assert_eq!(aborted.status, 204);
    let none = s3.call(&key, "GET", "/d1", &[("uploads", "")], &[], b"");
    assert!(tags(&none.text(), "UploadId").is_empty());

    let large: Vec<u8> = (0..(16 << 20) + 12345)
        .map(|i: u32| (i % 241) as u8)
        .collect();
    assert_eq!(s3.put(&key, "/d1/large.bin", &large).status, 200);
    assert_eq!(s3.get(&key, "/d1/large.bin").body, large);
    let bad_md5 = s3.call(
        &key,
        "PUT",
        "/d1/md5.txt",
        &[],
        &[("content-md5", "AAAAAAAAAAAAAAAAAAAAAA==")],
        b"x",
    );
    assert!(bad_md5.text().contains("BadDigest"), "{}", bad_md5.text());
    assert_eq!(s3.get(&key, "/d1/md5.txt").status, 404);
}

/// A body is taken only when every checksum sent with it is right, as a header or as a trailer.
#[test]
fn a_body_goes_in_only_with_the_checksums_it_came_with() {
    let s3 = S3::start();
    s3.disk("d1");
    let key = s3.key("d1", json!({}));
    let sha512 =
        "3a81oZNherrMQXNJriBBMRLm+k6JqX6iCp7u5ktV05ohkpkqJ0/BqDa6PCOj/uu9RU1EI2Q86A4qmslPpUyknw==";
    for (name, sum) in [
        ("crc32", "NSRBwg=="),
        ("sha512", sha512),
        ("md5", "kAFQmDzST7DWlj99KOF/cg=="),
        ("xxhash64", "RLws9a13CZk="),
        ("xxhash3", "eK9flIkvOVA="),
        ("xxhash128", "BrBatnM6YYV4r1+UiS85UA=="),
    ] {
        let header = format!("x-amz-checksum-{name}");
        let listed = format!("x-amz-meta-a, {header}");
        for (body, status) in [(b"abc", 200), (b"abd", 400)] {
            let path = format!("/d1/{name}-{status}");
            let put = s3.call(&key, "PUT", &path, &[], &[(&header, sum)], body);
            let trailers = [&header, &listed].map(|names| {
                let path = format!("{path}-{}", names.len());
                s3.stream(&key, &path, &[], body, (names, &header, sum))
            });
            for put in [&put, &trailers[0], &trailers[1]] {
                assert_eq!(put.status, status, "{name}: {}", put.text());
                assert_eq!(put.text().contains("BadDigest"), status == 400);
            }
        }
        let refused = s3.get(&key, &format!("/d1/{name}-400"));
        assert_eq!(refused.status, 404, "{name}");
    }
}

/// What the request asks for decides the operation, not the name a client puts in `x-id`: an operation
/// that is not served is not reached by the name of one that is.
#[test]
fn an_operation_that_is_not_served_stays_refused() {
    let s3 = S3::start();
    s3.disk("d1");
    let key = s3.key("d1", json!({}));
    assert_eq!(s3.put(&key, "/d1/f", b"one").status, 200);
    for (method, path, query, served) in [
        ("GET", "/d1", "prefix", "ListObjectsV2"),
        ("GET", "/d1", "abac", "ListObjectsV2"),
        ("GET", "/d1/f", "acl", "GetObject"),
        ("GET", "/d1/f", "annotation", "GetObject"),
        ("PUT", "/d1/f", "tagging", "PutObject"),
        ("PUT", "/d1/f", "renameObject", "PutObject"),
        ("PUT", "/d1/f", "annotation", "PutObject"),
        ("DELETE", "/d1/f", "annotation", "DeleteObject"),
    ] {
        let query = [(query, ""), ("x-id", served)];
        for query in [&query[..1], &query] {
            let asked = s3.call(&key, method, path, query, &[], b"");
            let refused = [400, 501].contains(&asked.status);
            assert!(refused, "{method} {query:?}: {}", asked.text());
        }
    }
    assert_eq!(s3.get(&key, "/d1/f").text(), "one");
}

/// Whoever holds a presigned URL can add no `x-amz-*` header to it, and none lasts over 7 days.
#[test]
fn a_presigned_url_allows_what_was_signed() {
    let s3 = S3::start();
    s3.disk("d1");
    let key = s3.key("d1", json!({}));
    assert_eq!(s3.put(&key, "/d1/f", b"one").status, 200);
    let url = s3.presign(&key, "PUT", "/d1/g", 7 * 86_400);
    let copied = ureq::put(&url).set("x-amz-copy-source", "/d1/f");
    assert_eq!(answer(copied.call()).status, 403);
    assert_eq!(s3.get(&key, "/d1/g").status, 404);
    assert_eq!(answer(ureq::put(&url).send_bytes(b"two")).status, 200);
    let long = s3.presign(&key, "GET", "/d1/f", 7 * 86_400 + 1);
    assert_eq!(answer(ureq::get(&long).call()).status, 400);
}

#[test]
fn keys_reach_one_disk_and_stop_when_revoked_expired_or_trashed() {
    let s3 = S3::start();
    s3.disk("d1");
    s3.disk("d2");
    let key = s3.key("d1", json!({}));
    assert_eq!(s3.put(&key, "/d1/f", b"one").status, 200);
    let other = s3.call(&key, "GET", "/d2", &[("list-type", "2")], &[], b"");
    assert!(
        other.status == 403 && other.text().contains("another disk"),
        "{}",
        other.text()
    );
    assert_eq!(s3.put(&key, "/d2/f", b"no").status, 403);
    let buckets = s3.get(&key, "/");
    assert_eq!(tags(&buckets.text(), "Name"), vec!["d1"]);

    let reader = s3.key("d1", json!({ "read_only": true }));
    assert_eq!(s3.get(&reader, "/d1/f").text(), "one");
    assert_eq!(s3.put(&reader, "/d1/g", b"no").status, 403);
    assert_eq!(
        s3.call(&reader, "DELETE", "/d1/f", &[], &[], b"").status,
        403
    );
    let forged = Key {
        id: reader.id.replace(".r.", ".w."),
        secret: reader.secret.clone(),
    };
    assert_eq!(s3.put(&forged, "/d1/g", b"no").status, 403);
    let wrong = Key {
        id: key.id.clone(),
        secret: "not-the-secret".to_string(),
    };
    assert_eq!(s3.get(&wrong, "/d1/f").status, 403);

    let url = s3.presign(&key, "GET", "/d1/f", 60);
    let presigned = answer(ureq::get(&url).call());
    assert_eq!(
        (presigned.status, presigned.text()),
        (200, "one".to_string())
    );
    let tampered = answer(ureq::get(&url.replace("/d1/f", "/d1/g")).call());
    assert_eq!(tampered.status, 403);

    let revoked = s3.key("d1", json!({}));
    assert_eq!(s3.get(&revoked, "/d1/f").status, 200);
    let (status, _) = s3.server.http(
        "DELETE",
        &format!("/v1/disks/d1/s3-keys/{}", revoked.id),
        None,
        &[],
    );
    assert_eq!(status, 204);
    let refused = s3.get(&revoked, "/d1/f");
    assert!(
        refused.status == 403 && refused.text().contains("revoked"),
        "{}",
        refused.text()
    );
    assert_eq!(s3.get(&key, "/d1/f").status, 200);
    let (status, _) = s3.server.http(
        "DELETE",
        &format!("/v1/disks/d2/s3-keys/{}", key.id),
        None,
        &[],
    );
    assert_eq!(status, 404);

    let short = s3.key("d1", json!({ "ttl_secs": 1 }));
    std::thread::sleep(Duration::from_millis(2100));
    let expired = s3.get(&short, "/d1/f");
    assert!(
        expired.status == 403 && expired.text().contains("expired"),
        "{}",
        expired.text()
    );
    assert_eq!(
        s3.server
            .json(
                "POST",
                "/v1/disks/d1/s3-keys",
                Some(json!({ "ttl_secs": 0 }))
            )
            .0,
        400
    );
    assert_eq!(
        s3.server
            .json("POST", "/v1/disks/nope/s3-keys", Some(json!({})))
            .0,
        404
    );

    assert_eq!(s3.server.json("DELETE", "/v1/disks/d1", None).0, 204);
    assert_eq!(s3.get(&key, "/d1/f").status, 403);
    assert_eq!(s3.server.json("POST", "/v1/disks/d1/undelete", None).0, 204);
    assert_eq!(s3.get(&key, "/d1/f").status, 403);
}

#[test]
fn writes_meet_mounts_quotas_excludes_and_checkpoints() {
    let s3 = S3::start();
    let limited = json!({ "limits": { "bytes": 100 } });
    assert_eq!(s3.server.json("PUT", "/v1/disks/d1", Some(limited)).0, 201);
    let key = s3.key("d1", json!({}));
    assert_eq!(s3.put(&key, "/d1/from-s3.txt", b"over s3").status, 200);
    let mut reader = s3
        .server
        .connect(&s3.server.token("d1", false), "reader")
        .unwrap();
    let names: Vec<Vec<u8>> = reader
        .tree()
        .into_iter()
        .filter(|node| node.attr.ino == ROOT_INO)
        .flat_map(|node| node.entries.unwrap_or_default())
        .map(|(name, _)| name)
        .collect();
    assert!(names.contains(&b"from-s3.txt".to_vec()), "{names:?}");
    let mut writer = s3
        .server
        .connect(&s3.server.token("d1", true), "writer")
        .unwrap();
    let ino = writer.commit_create(ROOT_INO, "from-mount.txt", Kind::File);
    writer.commit(vec![write(ino, 0, b"over the mount")], true);
    writer.bye();
    assert_eq!(s3.get(&key, "/d1/from-mount.txt").text(), "over the mount");
    let over = s3.put(&key, "/d1/big.bin", &[0u8; 200]);
    assert_eq!(over.status, 507, "{}", over.text());

    let (status, _) = s3.server.json(
        "POST",
        "/v1/disks/d1/snapshots",
        Some(json!({ "name": "before" })),
    );
    assert_eq!(status, 201);
    assert_eq!(s3.put(&key, "/d1/from-s3.txt", b"changed").status, 200);
    let old = s3.call(
        &key,
        "GET",
        "/d1/from-s3.txt",
        &[("versionId", "before")],
        &[],
        b"",
    );
    assert_eq!((old.status, old.text()), (200, "over s3".to_string()));
    assert_eq!(s3.get(&key, "/d1/from-s3.txt").text(), "changed");
    let unknown = s3.call(
        &key,
        "GET",
        "/d1/from-s3.txt",
        &[("versionId", "nope")],
        &[],
        b"",
    );
    assert!(
        unknown.text().contains("NoSuchVersion"),
        "{}",
        unknown.text()
    );

    let bucket = tempfile::tempdir().unwrap();
    let plain = json!({ "plain": { "store": format!("file://{}", bucket.path().display()), "exclude": ["agent/"] } });
    assert_eq!(s3.server.json("PUT", "/v1/disks/p1", Some(plain)).0, 201);
    let plain_key = s3.key("p1", json!({}));
    assert_eq!(s3.put(&plain_key, "/p1/top.txt", b"top").status, 200);
    assert_eq!(s3.put(&plain_key, "/p1/agent/x.txt", b"no").status, 403);
}

/// A disk over a bucket that was not listed yet answers 503 and why, not that a key is not there.
#[test]
fn a_disk_that_was_not_listed_serves_no_object() {
    let s3 = S3::start_with(&["--max-listed-objects", "1"]);
    let bucket = tempfile::tempdir().unwrap();
    for file in ["one", "two"] {
        std::fs::write(bucket.path().join(file), file).unwrap();
    }
    let body = json!({ "plain": { "store": format!("file://{}", bucket.path().display()) } });
    let create = || s3.server.json("PUT", "/v1/disks/p1", Some(body.clone())).0;
    assert_eq!(create(), 413);
    let key = s3.key("p1", json!({}));
    for answer in [s3.get(&key, "/p1/one"), s3.put(&key, "/p1/new", b"new")] {
        assert_eq!(
            (answer.status, answer.header("retry-after")),
            (503, Some("1"))
        );
        let text = answer.text();
        assert!(
            text.contains("ServiceUnavailable") && text.contains("still listing its bucket"),
            "{text}"
        );
    }
    std::fs::remove_file(bucket.path().join("two")).unwrap();
    assert_eq!(create(), 200, "the first create made it");
    assert_eq!(s3.get(&key, "/p1/one").text(), "one");
}

fn amz_date() -> String {
    let now = chrono::DateTime::from_timestamp(file_system::proto::unix_now() as i64, 0).unwrap();

    now.format("%Y%m%dT%H%M%SZ").to_string()
}

fn answer(result: Result<ureq::Response, ureq::Error>) -> Answer {
    let response = match result {
        Ok(response) => response,
        Err(ureq::Error::Status(_, response)) => response,
        Err(error) => panic!("{error}"),
    };
    let headers = response
        .headers_names()
        .into_iter()
        .map(|name| {
            let value = response.header(&name).unwrap_or_default().to_string();
            (name, value)
        })
        .collect();
    let status = response.status();
    let mut body = Vec::new();
    response.into_reader().read_to_end(&mut body).unwrap();

    Answer {
        status: status,
        headers: headers,
        body: body,
    }
}

/// The query as SigV4 signs it: sorted, each name and value URI-encoded.
fn canonical_query(query: &[(&str, &str)]) -> String {
    let mut pairs: Vec<String> = query
        .iter()
        .map(|(name, value)| format!("{}={}", encode(name), encode(value)))
        .collect();
    pairs.sort();

    pairs.join("&")
}

fn encode(text: &str) -> String {
    text.bytes()
        .map(|byte| match byte {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => {
                (byte as char).to_string()
            }
            _ => format!("%{byte:02X}"),
        })
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn hmac(key: &[u8], data: &str) -> Vec<u8> {
    let mut mac = Hmac::<Sha256>::new_from_slice(key).unwrap();
    mac.update(data.as_bytes());

    mac.finalize().into_bytes().to_vec()
}

/// The SigV4 signature of a canonical request made at `date`, in us-east-1.
fn sign(secret: &str, date: &str, canonical: &str) -> String {
    let scope = format!("{}/us-east-1/s3/aws4_request", &date[..8]);
    let to_sign = format!(
        "AWS4-HMAC-SHA256\n{date}\n{scope}\n{}",
        hex(&Sha256::digest(canonical.as_bytes()))
    );
    let mut signing = hmac(format!("AWS4{secret}").as_bytes(), &date[..8]);
    for part in ["us-east-1", "s3", "aws4_request"] {
        signing = hmac(&signing, part);
    }

    hex(&hmac(&signing, &to_sign))
}

/// The common prefixes of a listing, in order.
fn common_prefixes(xml: &str) -> Vec<String> {
    tags(xml, "CommonPrefixes")
        .iter()
        .flat_map(|block| tags(block, "Prefix"))
        .collect()
}

/// The text of every `<name>` element in an XML answer, in order.
fn tags(xml: &str, name: &str) -> Vec<String> {
    let (open, close) = (format!("<{name}>"), format!("</{name}>"));

    xml.split(&open)
        .skip(1)
        .filter_map(|rest| rest.split_once(&close).map(|(text, _)| text.to_string()))
        .collect()
}

/// The port counts among the server's connections and handshakes as the mount port does: a peer
/// with too many connections that sent no request yet is turned away, one that sent a request
/// has its place, and `--max-connections` holds for both ports together.
#[test]
fn the_port_has_the_caps_of_the_mount_port() {
    use std::io::Write;
    let s3 = S3::start_with(&["--max-handshakes-per-ip", "2", "--max-connections", "4"]);
    let open = || {
        let stream = std::net::TcpStream::connect(&s3.address).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_millis(500)))
            .unwrap();
        std::thread::sleep(Duration::from_millis(50));
        stream
    };
    let closed = |stream: &mut std::net::TcpStream| match stream.read(&mut [0u8; 1]) {
        Ok(count) => count == 0,
        Err(error) => error.kind() == std::io::ErrorKind::ConnectionReset,
    };
    let mut asked = [open(), open()];
    assert!(closed(&mut open()), "a third silent connection got in");
    for stream in &mut asked {
        stream
            .write_all(b"GET / HTTP/1.1\r\nhost: x\r\n\r\n")
            .unwrap();
        let mut answer = [0u8; 12];
        stream.read_exact(&mut answer).unwrap();
        assert_eq!(&answer, b"HTTP/1.1 403");
    }
    let (_third, _fourth) = (open(), open());
    let mut fifth = open();
    assert!(closed(&mut fifth), "a fifth connection got in");
    let mut mount = std::net::TcpStream::connect(s3.server.mounts_address()).unwrap();
    mount
        .set_read_timeout(Some(Duration::from_millis(500)))
        .unwrap();
    assert!(closed(&mut mount), "a mount got in over the cap");
}

/// What the server keeps under `.file-system/` is not served: parts of uploads in progress and
/// their records are read neither by GET and HEAD nor as the source of a copy.
#[test]
fn reserved_keys_are_not_read() {
    let s3 = S3::start();
    s3.disk("kept");
    let key = s3.key("kept", json!({}));
    let started = s3.call(&key, "POST", "/kept/big", &[("uploads", "")], &[], b"");
    assert_eq!(started.status, 200, "{}", started.text());
    let id = started.text();
    let id = id.split("<UploadId>").nth(1).unwrap();
    let id = id.split('<').next().unwrap();
    let record = format!("/kept/.file-system/uploads/{id}/key");
    let (status, _) = s3.server.json(
        "GET",
        &format!("/v1/disks/kept/file?path=/.file-system/uploads/{id}/key"),
        None,
    );
    assert_eq!(status, 200, "the record is not where this test looks");
    for method in ["GET", "HEAD"] {
        let read = s3.call(&key, method, &record, &[], &[], b"");
        assert_eq!(read.status, 403, "{method}: {}", read.text());
    }
    let source = [("x-amz-copy-source", &record[..])];
    let copied = s3.call(&key, "PUT", "/kept/copy", &[], &source, b"");
    assert_eq!(copied.status, 403, "{}", copied.text());
}

/// A body the server holds takes room in `--max-receive-bytes`, an XML one too. Without room the
/// request is told to slow down, also when its whole body is on the way, more of it than a connection
/// holds, but not when it sends for ever; a form upload, which the S3 layer would hold whole, is not taken.
#[test]
fn bodies_wait_for_room_and_are_told_to_slow_down() {
    use std::io::Write;
    let s3 = S3::start_with(&["--max-receive-bytes", "272629760"]);
    s3.disk("full");
    s3.disk("free");
    let full = s3.key("full", json!({}));
    let free = s3.key("free", json!({}));
    let form = b"--b\r\ncontent-disposition: form-data; name=\"key\"\r\n\r\nf\r\n\
        --b\r\ncontent-disposition: form-data; name=\"file\"\r\n\r\nx\r\n--b--\r\n";
    let kind = [("content-type", "multipart/form-data; boundary=b")];
    let posted = s3.call(&full, "POST", "/full", &[], &kind, form);
    assert_eq!(posted.status, 400, "{}", posted.text());

    let mut slow = std::net::TcpStream::connect(s3.server.admin_address()).unwrap();
    let length = file_system::proto::MAX_COMMIT_BYTES + (1 << 20) - 1;
    let head = format!(
        "PUT /v1/disks/full/file?path=/slow HTTP/1.1\r\nhost: file-system\r\nauthorization: Bearer {}\r\n\
         content-length: {length}\r\n\r\n",
        common::ADMIN_SECRET
    );
    slow.write_all(head.as_bytes()).unwrap();
    slow.write_all(&[1u8; 4096]).unwrap();
    std::thread::sleep(Duration::from_millis(300));
    let small = s3.call(&full, "PUT", "/full/small", &[], &[], &[1u8; 4096]);
    assert_eq!(small.status, 200, "{}", small.text());
    let large = vec![1u8; 48 << 20];
    let put = s3.call(&full, "PUT", "/full/f", &[], &[], &large);
    assert_eq!(put.status, 503, "{}", put.text());
    assert_eq!(put.header("retry-after"), Some("1"));
    assert!(put.text().contains("SlowDown"), "{}", put.text());
    let trailer = ("x-amz-checksum-md5", "x-amz-checksum-md5", "");
    let streamed = s3.stream(&full, "/full/f", &[], &large, trailer);
    assert_eq!(streamed.status, 503, "{}", streamed.text());
    let url = s3.presign(&full, "PUT", "/full/f", 600);
    let path = url.strip_prefix(&format!("http://{}", s3.address)).unwrap();
    let mut endless = std::net::TcpStream::connect(&s3.address).unwrap();
    let head = format!(
        "PUT {path} HTTP/1.1\r\nhost: {}\r\ncontent-length: {}\r\n\r\n",
        s3.address,
        4u64 << 30
    );
    endless.write_all(head.as_bytes()).unwrap();
    let taken = (0..4096)
        .take_while(|_| endless.write_all(&large[..1 << 20]).is_ok())
        .count();
    assert!((64..192).contains(&taken), "{taken} MiB");
    let xml = format!(
        "<Delete>{}</Delete>",
        "<Object><Key>small</Key></Object>".repeat(70_000)
    );
    let deleted = s3.call(
        &full,
        "POST",
        "/full",
        &[("delete", "")],
        &[],
        xml.as_bytes(),
    );
    assert_eq!(deleted.status, 503, "{}", deleted.text());
    let other = s3.call(&free, "PUT", "/free/f", &[], &[], &vec![1u8; 20 << 20]);
    assert_eq!(other.status, 200, "{}", other.text());
}

/// An object that does not say how long it is takes room as its bytes arrive, and a sender that
/// makes almost no progress is told so.
#[test]
fn an_object_of_unknown_length_takes_room_as_it_arrives() {
    use std::io::{Read, Write};
    let s3 = S3::start_with(&["--max-receive-bytes", "272629760", "--idle-secs", "4"]);
    s3.disk("d");
    let key = s3.key("d", json!({}));
    let url = s3.presign(&key, "PUT", "/d/f", 600);
    let path = url.strip_prefix(&format!("http://{}", s3.address)).unwrap();
    let start = || {
        let mut stream = std::net::TcpStream::connect(&s3.address).unwrap();
        let head = format!(
            "PUT {path} HTTP/1.1\r\nhost: {}\r\ntransfer-encoding: chunked\r\n\r\n",
            s3.address
        );
        stream.write_all(head.as_bytes()).unwrap();
        stream.write_all(b"3\r\nabc\r\n").unwrap();
        stream
    };
    let status = |stream: &mut std::net::TcpStream| {
        let mut answer = [0u8; 12];
        stream.read_exact(&mut answer).unwrap();
        String::from_utf8_lossy(&answer[9..]).into_owned()
    };
    let mut object = start();
    std::thread::sleep(Duration::from_millis(300));
    let path = "/v1/disks/d/file?path=/large";
    let large = vec![1u8; file_system::proto::MAX_COMMIT_BYTES];
    let put = s3.server.http("PUT", path, Some(&large), &[]);
    assert_eq!(put.0, 200, "3 bytes took the room of the disk");
    let rest = vec![b'd'; 20 << 20];
    for part in rest.chunks(1 << 20) {
        object.write_all(b"100000\r\n").unwrap();
        object.write_all(part).unwrap();
        object.write_all(b"\r\n").unwrap();
    }
    object.write_all(b"0\r\n\r\n").unwrap();
    assert_eq!(status(&mut object), "200");
    let got = s3.get(&key, "/d/f");
    assert!(got.body == [&b"abc"[..], &rest].concat());

    let mut slow = start();
    assert_eq!(status(&mut slow), "400");
}

/// Downloads that nobody reads hold little of the server's memory: the pieces of an object have
/// room in `--max-send-bytes` until they are sent.
#[test]
fn downloads_that_are_not_read_hold_little() {
    use std::io::Write;
    let s3 = S3::start_with(&["--max-send-bytes", "67108864"]);
    s3.disk("d1");
    let key = s3.key("d1", json!({}));
    let made = s3.call(&key, "PUT", "/d1/f", &[], &[], &vec![7u8; 64 << 20]);
    assert_eq!(made.status, 200, "{}", made.text());
    let url = s3.presign(&key, "GET", "/d1/f", 60);
    let path = &url[url.find("/d1/f").unwrap()..];
    let ask = format!("GET {path} HTTP/1.1\r\nhost: {}\r\n\r\n", s3.address);
    let before = s3.server.rss_bytes();
    let stuck: Vec<std::net::TcpStream> = (0..150)
        .map(|_| {
            let mut stream = std::net::TcpStream::connect(&s3.address).unwrap();
            stream.write_all(ask.as_bytes()).unwrap();
            stream
        })
        .collect();
    std::thread::sleep(Duration::from_secs(2));
    let grown = s3.server.rss_bytes().saturating_sub(before) >> 20;
    let metrics = String::from_utf8(s3.server.http("GET", "/metrics", None, &[]).1).unwrap();
    assert!(grown < 100, "{grown} MiB");
    assert!(
        metrics.contains(&format!("file_system_sending_bytes {}", 32 << 20)),
        "the pieces that wait to be sent have no room: {metrics}"
    );
    drop(stuck);
}

/// On a disk made again under the same id, the old disk's access key, ETag and multipart upload
/// are worth nothing.
#[test]
fn what_s3_gave_for_a_deleted_disk_is_void() {
    let s3 = S3::start();
    s3.disk("d1");
    let old_key = s3.key("d1", json!({}));
    let old = s3.put(&old_key, "/d1/a", b"old");
    let old_etag = old.header("etag").unwrap().to_string();
    let uploads = [("uploads", "")];
    let started = s3.call(&old_key, "POST", "/d1/big", &uploads, &[], b"");
    let upload = tags(&started.text(), "UploadId").remove(0);
    let purge = || s3.server.json("DELETE", "/v1/disks/d1?purge=1", None).0;
    // The key is of an earlier second than the purge.
    std::thread::sleep(Duration::from_millis(1100));
    assert_eq!(purge(), 204);
    s3.disk("d1");
    assert_eq!(s3.call(&old_key, "GET", "/d1/a", &[], &[], b"").status, 403);
    let key = s3.key("d1", json!({}));
    assert_eq!(s3.put(&key, "/d1/a", b"new").status, 200);
    let stale = [("if-match", old_etag.as_str())];
    let edit = s3.call(&key, "PUT", "/d1/a", &[], &stale, b"stale edit");
    assert_eq!(edit.status, 412, "{}", edit.text());
    let part = [("partNumber", "1"), ("uploadId", upload.as_str())];
    let part = s3.call(&key, "PUT", "/d1/big", &part, &[], b"part");
    assert_eq!(part.status, 404, "{}", part.text());
    assert_eq!(s3.call(&key, "GET", "/d1/a", &[], &[], b"").body, b"new");
}
