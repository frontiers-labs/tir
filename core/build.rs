use tir_cdsl::OutputKind::{OpDef, Program, Query};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    tir_cdsl::compile([
        ("core::ir::*", Program("ir_program.rs")),
        ("core::ir::signatures::*", Query("signature_sites.rs")),
        ("core::passes::fixups::*", Program("fixups.rs")),
        #[cfg(feature = "interp")]
        ("core::interp::*", Program("interp.rs")),
        ("core::ir::interfaces::*", OpDef("interfaces.rs")),
        ("core::dialects::builtin::*", OpDef("builtin.rs")),
        ("core::dialects::fp::*", OpDef("fp.rs")),
        ("core::dialects::asm::*", OpDef("asm_ops.rs")),
        ("core::dialects::cfg::*", OpDef("cfg_ops.rs")),
        ("core::dialects::func::*", OpDef("func_ops.rs")),
        ("core::dialects::layout::*", OpDef("layout_ops.rs")),
        ("core::dialects::ptr::*", OpDef("ptr_ops.rs")),
        ("core::dialects::scf::*", OpDef("scf_ops.rs")),
        ("core::dialects::state::*", OpDef("state_ops.rs")),
        ("core::dialects::type_def::*", OpDef("type_def_ops.rs")),
        ("core::dialects::vector::*", OpDef("vector_ops.rs")),
        ("core::eqsat::*", Program("eqsat.rs")),
        ("core::analysis::*", Program("analyses.rs")),
        ("core::state_forks::*", Program("state_forks.rs")),
        ("core::passes::dce::*", Program("dce.rs")),
        ("core::passes::memopt::*", Program("memopt.rs")),
        ("core::passes::native::*", Program("native.rs")),
        ("core::passes::native_stack::*", Program("native_stack.rs")),
        ("core::passes::destructure::*", Program("destructure.rs")),
        ("core::passes::restructure::*", Program("restructure.rs")),
        ("core::passes::regalloc::*", Program("regalloc.rs")),
    ])?;
    Ok(())
}
