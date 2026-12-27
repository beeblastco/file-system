# The CSI driver image: file-system-csi plus the file-system binary it runs for each mount. Build from the
# repository root: docker build -f csi/Dockerfile .
FROM rust:1-bookworm@sha256:ee8a3230f0354f37138a93947f3e75893448215e160623e125340aa2da114b1d AS build
WORKDIR /src
COPY . .
ARG CARGO_BUILD_JOBS
ARG FILE_SYSTEM_COMMIT
RUN --mount=type=cache,target=/usr/local/cargo/registry \
    --mount=type=cache,target=/src/target \
    cargo build --release --locked -p file-system -p file-system-csi \
    && cp target/release/file-system target/release/file-system-csi /usr/local/bin/

# The node plugin runs as root in a privileged container to mount FUSE; the controller runs
# as nonroot (the chart sets the user).
FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c
RUN apt-get update \
    && apt-get install -y --no-install-recommends fuse3 ca-certificates \
    && rm -rf /var/lib/apt/lists/*
COPY --from=build /usr/local/bin/file-system /usr/local/bin/file-system-csi /usr/local/bin/
ENTRYPOINT ["/usr/local/bin/file-system-csi"]
