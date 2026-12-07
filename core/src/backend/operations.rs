use tir::{
    BlockHandle, ResourceAccess, ResourceEffect, ResourceEffects, Terminator,
    builtin::StateResource,
};

use super::{ControlFlow, InstrInfo, MachineInstruction};

include!(concat!(env!("OUT_DIR"), "/asm_ops.rs"));

pub type VirtualReturnOp = VretOp;
pub type VirtualReturnOpBuilder = VretOpBuilder;
pub type VirtualBranchOp = VbrOp;
pub type VirtualBranchOpBuilder = VbrOpBuilder;
pub type ParallelCopyOp = PcopyOp;
pub type ParallelCopyOpBuilder = PcopyOpBuilder;
pub type VirtualCallOp = VcallOp;
pub type VirtualCallOpBuilder = VcallOpBuilder;
pub type VirtualIndirectCallOp = VcallIndirectOp;
pub type VirtualIndirectCallOpBuilder = VcallIndirectOpBuilder;

const fn virtual_info(name: &'static str, control_flow: ControlFlow) -> InstrInfo {
    InstrInfo {
        name,
        mnemonic: name,
        control_flow,
        program: tir::backend::exec::Program::Unsupported("virtual operation"),
        ..InstrInfo::BASE
    }
}

const fn virtual_call_info(name: &'static str) -> InstrInfo {
    InstrInfo {
        effects: tir::backend::MemoryEffects {
            reads: true,
            writes: true,
        },
        ..virtual_info(name, ControlFlow::Unconditional)
    }
}

impl SectionOp {
    pub fn body(&self) -> BlockHandle {
        let region_id = self.0.regions()[0];
        let entry = self.0.context.get_region(region_id).entry_block();
        self.0.context.get_block(entry)
    }
}

impl SymbolOp {
    pub fn body(&self) -> BlockHandle {
        let region_id = self.0.regions()[0];
        let entry = self.0.context.get_region(region_id).entry_block();
        self.0.context.get_block(entry)
    }
}

impl Terminator for SectionEndOp {}
tir::register_op_interface!(SectionEndOp, Terminator);

impl Terminator for SymbolEndOp {}
tir::register_op_interface!(SymbolEndOp, Terminator);

impl tir::Speculatable for SymbolAddressOp {}
impl tir::Pure for SymbolAddressOp {}
tir::register_op_interface!(SymbolAddressOp, tir::Speculatable, tir::Pure);

impl Terminator for BlockEndOp {}
tir::register_op_interface!(BlockEndOp, Terminator);

impl Terminator for VirtualReturnOp {}
impl MachineInstruction for VirtualReturnOp {
    fn info(&self) -> &'static InstrInfo {
        static INFO: InstrInfo = virtual_info("vret", ControlFlow::Unconditional);
        &INFO
    }

    fn instance(&self) -> &tir::OpHandle {
        &self.0
    }
}
tir::register_op_interface!(VirtualReturnOp, Terminator, MachineInstruction);

impl Terminator for VirtualBranchOp {
    fn successors(&self) -> Vec<tir::BlockId> {
        super::branch_successors(self)
    }
}
impl MachineInstruction for VirtualBranchOp {
    fn info(&self) -> &'static InstrInfo {
        static INFO: InstrInfo = virtual_info("vbr", ControlFlow::Unconditional);
        &INFO
    }

    fn instance(&self) -> &tir::OpHandle {
        &self.0
    }
}
tir::register_op_interface!(VirtualBranchOp, Terminator, MachineInstruction);

impl MachineInstruction for ParallelCopyOp {
    fn info(&self) -> &'static InstrInfo {
        static INFO: InstrInfo = virtual_info("pcopy", ControlFlow::None);
        &INFO
    }

    fn instance(&self) -> &tir::OpHandle {
        &self.0
    }
}
tir::register_op_interface!(ParallelCopyOp, MachineInstruction);

impl MachineInstruction for VirtualCallOp {
    fn info(&self) -> &'static InstrInfo {
        static INFO: InstrInfo = virtual_call_info("vcall");
        &INFO
    }

    fn instance(&self) -> &tir::OpHandle {
        &self.0
    }
}

impl MachineInstruction for VirtualIndirectCallOp {
    fn info(&self) -> &'static InstrInfo {
        static INFO: InstrInfo = virtual_call_info("vcall_indirect");
        &INFO
    }

    fn instance(&self) -> &tir::OpHandle {
        &self.0
    }
}

fn call_effects(op: &tir::OpHandle) -> Vec<ResourceEffect> {
    vec![ResourceEffect {
        resource: StateResource::Memory,
        access: ResourceAccess::Change,
        observed: op.state_operands().into_vec(),
        produced: op.state_results().into_vec(),
    }]
}

impl ResourceEffects for VirtualCallOp {
    fn resource_effects(&self) -> Vec<ResourceEffect> {
        call_effects(&self.0)
    }
}

impl ResourceEffects for VirtualIndirectCallOp {
    fn resource_effects(&self) -> Vec<ResourceEffect> {
        call_effects(&self.0)
    }
}

tir::register_op_interface!(VirtualCallOp, MachineInstruction, ResourceEffects);
tir::register_op_interface!(VirtualIndirectCallOp, MachineInstruction, ResourceEffects);
