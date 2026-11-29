use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    tir_cdsl::compile([
        ("fcc::*", tir_cdsl::OutputKind::OpDef("cir.rs")),
        (
            "fcc::data::*",
            tir_cdsl::OutputKind::Program("data_program.rs"),
        ),
    ])?;
    Ok(())
}
