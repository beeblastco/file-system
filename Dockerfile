FROM rust:1-bookworm AS build
WORKDIR /src
COPY . .
RUN cargo build --release --locked

# TLS and secrets come from flags and env: BYEOL_TOKEN_SECRET, BYEOL_TOKEN_SECRET_PREVIOUS and
# BYEOL_ADMIN_SECRET, each at least 32 bytes. A non-loopback bind needs --tls-cert and --tls-key,
# or --insecure.
FROM gcr.io/distroless/cc-debian12:nonroot
COPY --from=build /src/target/release/byeol /usr/local/bin/byeol
USER nonroot
VOLUME /data
EXPOSE 7070 7071
ENTRYPOINT ["/usr/local/bin/byeol"]
CMD ["serve"]
