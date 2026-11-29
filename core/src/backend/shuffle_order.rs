use crate::{Executable, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct ShuffleMachineOrderPass;

impl ShuffleMachineOrderPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(ShuffleMachineOrderPass, "shuffle-machine-order");

impl Pass for ShuffleMachineOrderPass {
    fn name(&self) -> &'static str {
        "shuffle-machine-order"
    }
    fn schedule(&self, _root: OpId) -> Result<Executable, PassError> {
        Ok(Executable::empty())
    }
}
