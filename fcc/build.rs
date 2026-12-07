use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    graphlog_lang::compile([("fcc::cir::*", graphlog_lang::OutputKind::OpDef("cir.rs"))])?;
    Ok(())
}
