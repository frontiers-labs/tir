#![allow(non_snake_case)]

use tir::{Operation, Terminator, ValueId};

include!(concat!(env!("OUT_DIR"), "/spirv_manual.rs"));

impl Terminator for ModuleEndOp {}
tir::register_op_interface!(ModuleEndOp, Terminator);

impl Terminator for ReturnOp {}
tir::register_op_interface!(ReturnOp, Terminator);

impl AccessChainOp {
    pub fn base(&self) -> ValueId {
        self.operands()[0]
    }

    pub fn indices(&self) -> tir::ValueIds {
        self.operands()[1..].into()
    }
}
