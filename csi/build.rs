// Compiles the vendored CSI spec with protox, so the build needs no protoc.
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let descriptors = protox::compile(["csi.proto"], ["proto"])?;
    tonic_prost_build::configure()
        .build_client(false)
        .generate_default_stubs(true)
        .compile_fds(descriptors)?;
    println!("cargo:rerun-if-changed=proto/csi.proto");

    Ok(())
}
