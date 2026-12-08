use graphlog_lang::OutputKind::{OpDef, Program};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    graphlog_lang::compile([
        ("core::meta::*", OpDef("core_meta.rs")),
        ("core::dialects::builtin::*", OpDef("builtin_ops.rs")),
        ("core::dialects::fp::*", OpDef("fp_ops.rs")),
        ("core::dialects::ptr::*", OpDef("ptr_ops.rs")),
        ("core::dialects::cfg::*", OpDef("cfg_ops.rs")),
        ("core::dialects::scf::*", OpDef("scf_ops.rs")),
        ("core::dialects::func::*", OpDef("func_ops.rs")),
        ("core::dialects::layout::*", OpDef("layout_ops.rs")),
        ("core::dialects::state::*", OpDef("state_ops.rs")),
        ("core::dialects::type_def::*", OpDef("type_def_ops.rs")),
        ("core::dialects::vector::*", OpDef("vector_ops.rs")),
        ("core::dialects::asm::*", OpDef("asm_ops.rs")),
        ("core::eqsat::*", Program("eqsat.rs")),
        ("core::egraph_apply::*", Program("egraph_apply.rs")),
        ("core::passes::dce::*", Program("dce.rs")),
        ("core::passes::memopt::*", Program("memopt.rs")),
        (
            "core::passes::lower_switches::*",
            Program("lower_switches.rs"),
        ),
        ("core::passes::branch_prob::*", Program("branch_prob.rs")),
        ("core::passes::insn_sched::*", Program("insn_sched.rs")),
        ("core::passes::block_layout::*", Program("block_layout.rs")),
        (
            "core::passes::regalloc_prep::*",
            Program("regalloc_prep.rs"),
        ),
        ("core::passes::regalloc::*", Program("regalloc.rs")),
        ("core::passes::abi_lower::*", Program("abi_lower.rs")),
        ("core::passes::stack_lower::*", Program("stack_lower.rs")),
        ("core::isel::*", Program("isel.rs")),
        ("core::passes::restructure::*", Program("restructure.rs")),
        ("core::passes::destructure::*", Program("destructure.rs")),
    ])?;
    Ok(())
}
