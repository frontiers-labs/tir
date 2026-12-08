use crate::backend::{
    AbiLowerPass, InstructionSchedulePass, MachineBlockLayoutPass, SchedMode, StackLowerPass,
    TargetMachine, isel::InstructionSelectPass, regalloc::RegisterAllocationPass,
};
use crate::passes::{DeadCodeEliminationPass, DestructurePass, LowerSwitchesPass, MemoryOptPass};
use tir::{Context, Operation, PassError, PassManager, builtin::ModuleOp};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StopAfter {
    ISel,
    RegAlloc,
    Finalize,
}

/// Backend optimization tier controlling scheduling and basic-block layout.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum BackendOptLevel {
    /// No scheduling or block layout (fastest compile time).
    #[default]
    O0,
    /// Post-RA instruction scheduling + basic-block layout.
    O1,
    /// Pre-RA scheduling + Post-RA scheduling + basic-block layout.
    O2,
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
    oracles: Oracles,
) -> PassManager {
    build_pipeline_with_opt(target, context, stop, BackendOptLevel::O0, oracles)
}

pub fn build_pipeline_with_opt(
    target: &dyn TargetMachine,
    context: &Context,
    stop: StopAfter,
    opt: BackendOptLevel,
    _oracles: Oracles,
) -> PassManager {
    let mut pm = PassManager::new();
    let isel = target.isel_pass(context);
    add_selection(&mut pm, isel);
    if stop == StopAfter::Finalize {
        pm.add_pass(AbiLowerPass::for_target(target, context));
        pm.add_pass(DeadCodeEliminationPass::new());
        pm.add_pass(StackLowerPass::for_target(target));
    } else {
        pm.add_pass(DeadCodeEliminationPass::new());
    }
    match stop {
        StopAfter::ISel => {}
        StopAfter::RegAlloc => {
            if opt >= BackendOptLevel::O2 {
                pm.add_pass(InstructionSchedulePass::for_target(
                    target,
                    SchedMode::PreRa,
                ));
            }
            pm.add_pass(RegisterAllocationPass::for_target(target, context));
        }
        StopAfter::Finalize => {
            if opt >= BackendOptLevel::O2 {
                pm.add_pass(InstructionSchedulePass::for_target(
                    target,
                    SchedMode::PreRa,
                ));
            }
            pm.add_pass(RegisterAllocationPass::for_target_physical(target, context));
            if opt >= BackendOptLevel::O1 {
                pm.add_pass(InstructionSchedulePass::for_target(
                    target,
                    SchedMode::PostRa,
                ));
                pm.add_pass(MachineBlockLayoutPass::for_target(target));
            }
        }
    }
    pm
}

fn add_selection(pm: &mut PassManager, isel: InstructionSelectPass) {
    pm.add_pass(DestructurePass::new());
    pm.add_pass(LowerSwitchesPass::new());
    pm.add_pass(isel);
}

pub fn lower_and_emit(
    target: &dyn TargetMachine,
    context: &Context,
    module: &ModuleOp,
    isel: InstructionSelectPass,
    oracles: Oracles,
    emit: impl FnMut(&Context, &tir::OpHandle) -> Result<(), String>,
) -> Result<(), String> {
    lower_and_emit_with_opt(
        target,
        context,
        module,
        isel,
        BackendOptLevel::O0,
        oracles,
        emit,
    )
}

pub fn lower_and_emit_with_opt(
    target: &dyn TargetMachine,
    context: &Context,
    module: &ModuleOp,
    isel: InstructionSelectPass,
    opt: BackendOptLevel,
    _oracles: Oracles,
    mut emit: impl FnMut(&Context, &tir::OpHandle) -> Result<(), String>,
) -> Result<(), String> {
    let _ = target.native_return().ok_or_else(|| {
        format!(
            "target '{}' does not support native lowering",
            target.name()
        )
    })?;
    let mut pm = PassManager::new();
    if opt >= BackendOptLevel::O1 {
        pm.add_pass(MemoryOptPass::new());
        pm.add_pass(DeadCodeEliminationPass::new());
    }
    add_selection(&mut pm, isel);
    pm.add_pass(AbiLowerPass::for_target(target, context));
    pm.add_pass(DeadCodeEliminationPass::new());
    pm.add_pass(StackLowerPass::for_target(target));
    if opt >= BackendOptLevel::O2 {
        pm.add_pass(InstructionSchedulePass::for_target(
            target,
            SchedMode::PreRa,
        ));
    }
    pm.add_pass(RegisterAllocationPass::for_target_physical(target, context));
    if opt >= BackendOptLevel::O1 {
        pm.add_pass(InstructionSchedulePass::for_target(
            target,
            SchedMode::PostRa,
        ));
        pm.add_pass(MachineBlockLayoutPass::for_target(target));
    }
    pm.run(context, module.id())
        .map_err(|error| format!("pass pipeline failed: {error}"))?;

    for id in module.body().op_ids() {
        emit(context, &context.get_op(id))?;
    }
    Ok(())
}
