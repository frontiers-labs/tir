use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    #[cfg(target_os = "linux")]
    println!("cargo:rustc-link-arg-bin=fcc=-no-pie");
    graphlog_lang::compile([("fcc::cir::*", graphlog_lang::OutputKind::OpDef("cir.rs"))])?;
    Ok(())
}
