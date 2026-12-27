FROM rust:1-bookworm@sha256:ee8a3230f0354f37138a93947f3e75893448215e160623e125340aa2da114b1d AS build
WORKDIR /src
COPY . .
# What `file-system --version` names, "unknown" without it.
ARG FILE_SYSTEM_COMMIT
RUN cargo build --release --locked && mkdir /data

# TLS and secrets come from flags and env: FILE_SYSTEM_TOKEN_SECRET, FILE_SYSTEM_TOKEN_SECRET_PREVIOUS and
# FILE_SYSTEM_ADMIN_SECRET, each at least 32 bytes. A non-loopback bind needs --tls-cert and --tls-key,
# or --insecure.
FROM gcr.io/distroless/cc-debian12:nonroot@sha256:9dac0a79194e45a7da0158a9c6da57b217585af0786db3845d1f0ec1a0dd182f
COPY --from=build /src/target/release/file-system /usr/local/bin/file-system
# A new volume takes the owner of the directory it is mounted on.
COPY --from=build --chown=nonroot:nonroot /data /data
USER nonroot
VOLUME /data
EXPOSE 7070 7071
ENTRYPOINT ["/usr/local/bin/file-system"]
CMD ["serve"]
