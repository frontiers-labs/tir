use crate::{CompiledPass, OpId, Pass, PassError};

mod generated {
    include!(concat!(env!("OUT_DIR"), "/eqsat.rs"));
}

#[derive(Clone, Default)]
pub struct InstCombineNodesPass;

impl InstCombineNodesPass {
    pub fn new() -> Self {
        Self
    }
    pub fn trusting() -> Self {
        Self
    }
    fn parse(args: &str) -> Result<Self, String> {
        match args {
            "" | "trusted" => Ok(Self),
            other => Err(format!("instcombine-nodes takes `trusted`, not `{other}`")),
        }
    }
}

crate::register_pass!(
    InstCombineNodesPass,
    "instcombine-nodes",
    InstCombineNodesPass::parse
);

impl Pass for InstCombineNodesPass {
    fn name(&self) -> &'static str {
        "instcombine-nodes"
    }
    fn schedule(&self, root: OpId) -> Result<CompiledPass, PassError> {
        CompiledPass::from_bitcode(generated::BITCODE, vec![root.number()])
    }
}
