use crate::backend::{
    TargetMachine, isel::InstructionSelectPass, lower::OpLoweringPass,
    regalloc::RegisterAllocationPass,
};
use crate::passes::{DeadCodeEliminationPass, DestructurePass, MemoryOptPass};
use tir::{Context, Operation, PassError, PassManager, builtin::ModuleOp};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StopAfter {
    ISel,
    RegAlloc,
    Finalize,
}

/// The oracles a differential-testing variant turns on. All of them are
/// semantics-preserving by construction, so a divergence under one is a fact the
/// form does not carry; none is on in production.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Oracles {
    /// Re-linearize every machine block by a seeded random topological order of
    /// its dependence graph, once after selection and once after allocation
    /// (see [`crate::backend::ShuffleMachineOrderPass`]).
    pub shuffle_machine_order: bool,
}

pub fn structure(_context: &Context, _root: tir::OpHandle) -> Result<(), PassError> {
    Ok(())
}

pub fn build_pipeline(
    target: &dyn TargetMachine,
    context: &Context,
    stop: StopAfter,
    _oracles: Oracles,
) -> PassManager {
    let mut pm = PassManager::new();
    add_selection(&mut pm, context, target.isel_pass(context));
    if stop != StopAfter::ISel {
        pm.add_pass(RegisterAllocationPass::for_target(target, context));
    }
    pm
}

fn add_selection(pm: &mut PassManager, context: &Context, isel: InstructionSelectPass) {
    pm.add_pass(DestructurePass::new());
    pm.add_pass(OpLoweringPass::lower_switches(context));
    pm.add_pass(DeadCodeEliminationPass::new());
    pm.add_pass(isel);
    pm.add_pass(DeadCodeEliminationPass::new());
}

pub fn lower_and_emit(
    target: &dyn TargetMachine,
    context: &Context,
    module: &ModuleOp,
    isel: InstructionSelectPass,
    _oracles: Oracles,
    mut emit: impl FnMut(&Context, &tir::OpHandle) -> Result<(), String>,
) -> Result<(), String> {
    let native_return = target.native_return().ok_or_else(|| {
        format!(
            "target '{}' does not support native lowering",
            target.name()
        )
    })?;
    let mut pm = PassManager::new();
    pm.add_pass(MemoryOptPass::new());
    add_selection(&mut pm, context, isel);
    pm.add_pass(OpLoweringPass::prepare_abi(target, context));
    if let Some(lower_stack) = OpLoweringPass::lower_stack(target, context) {
        pm.add_pass(lower_stack);
    }
    pm.add_pass(RegisterAllocationPass::for_target(target, context));
    if let Some(preserve_stack) = OpLoweringPass::preserve_stack(target, context) {
        pm.add_pass(preserve_stack);
    }
    pm.add_pass(OpLoweringPass::for_target(target, context, native_return));
    pm.run(context, module.id())
        .map_err(|error| format!("pass pipeline failed: {error}"))?;

    for id in module.body().op_ids() {
        emit(context, &context.get_op(id))?;
    }
    Ok(())
}
