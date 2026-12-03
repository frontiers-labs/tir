use std::path::{Path, PathBuf};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("cargo:rerun-if-changed=src/isel_synth/synth.cdsl");
    if std::env::var_os("CARGO_FEATURE_RUST_CLI").is_none() {
        return Ok(());
    }
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").ok_or("OUT_DIR missing")?);
    let mut checked = tir_cdsl::CheckedProgram::from_file(Path::new("src/isel_synth/synth.cdsl"))?;
    let rust = checked.emit_for_mode(None, tir_cdsl::erase::EraseMode::Program)?;
    std::fs::write(out_dir.join("synth_cdsl.rs"), rust)?;
    Ok(())
}
