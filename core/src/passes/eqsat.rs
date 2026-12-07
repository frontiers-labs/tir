//! Equality saturation pass executed on Graphlog (`core/defs/eqsat/mod.glog`).

use crate::{CompiledPass, OpId, Pass, PassError};

mod generated {
    include!(concat!(env!("OUT_DIR"), "/eqsat.rs"));
}

/// Saturate algebraic, bitwise, and memory equations via Graphlog `GLOG` v1 bitcode.
#[derive(Default)]
pub struct EqSatPass;

impl EqSatPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(EqSatPass, "eqsat");

impl Pass for EqSatPass {
    fn name(&self) -> &'static str {
        "eqsat"
    }

    fn schedule(&self, root: OpId) -> Result<CompiledPass, PassError> {
        CompiledPass::from_bitcode(generated::BITCODE, vec![root.number()])
    }
}
