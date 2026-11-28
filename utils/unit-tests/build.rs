use tmdl::{Action, Compiler, OutputKind};

fn main() {
    let input = "tests/conditional-latency.tmdl";
    let output = std::env::var("OUT_DIR").unwrap();
    use tir_cdsl::OutputKind::{OpDef, Program};
    tir_cdsl::compile([
        ("tir-unit-tests::*", OpDef("core_fixtures.rs")),
        ("tir-unit-tests::dialects::test::*", OpDef("eqsat_ops.rs")),
        ("tir-unit-tests::eqsat::*", Program("eqsat_test_program.rs")),
        (
            "tir-unit-tests::replace::*",
            Program("replace_test_program.rs"),
        ),
    ])
    .unwrap();
    println!("cargo:rerun-if-changed={input}");
    for (action, name) in [
        (Action::EmitRust, "latency.rs"),
        (Action::EmitOperationList, "latency_ops.rs"),
    ] {
        Compiler::builder()
            .action(action)
            .dialect(Some("latency".to_string()))
            .output(OutputKind::File(format!("{output}/{name}")))
            .add_input(input)
            .build()
            .compile_with_rust_writer(|source, package| {
                Ok(tir_cdsl::CheckedProgram::emit_rust_source(source, package)?)
            })
            .unwrap();
    }
}
