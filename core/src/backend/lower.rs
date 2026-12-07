use std::sync::Arc;

use tir::{CompiledPass, Context, OpId, Pass, PassError};

use crate::backend::TargetMachine;
use crate::backend_commit::BackendPassConfig;

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/native.rs"));
}

/// Publish native instructions in assembly form after register allocation.
pub(super) struct OpLoweringPass {
    stage: NativeStage,
    backend: Option<Arc<BackendPassConfig>>,
}

#[derive(Clone, Copy)]
#[repr(u32)]
enum NativeStage {
    LowerSwitches = 0,
    PrepareAbi = 1,
    LowerStack = 2,
    PreserveStack = 3,
    Finalize = 4,
}

impl OpLoweringPass {
    pub(super) fn lower_switches(_context: &Context) -> Self {
        Self {
            stage: NativeStage::LowerSwitches,
            backend: None,
        }
    }

    pub(super) fn lower_stack(target: &dyn TargetMachine, context: &Context) -> Option<Self> {
        let _ = target.stack_address()?;
        Some(Self {
            stage: NativeStage::LowerStack,
            backend: Some(Arc::new(BackendPassConfig::from_target(target, context))),
        })
    }

    pub(super) fn preserve_stack(target: &dyn TargetMachine, context: &Context) -> Option<Self> {
        let _ = target.stack_address()?;
        Some(Self {
            stage: NativeStage::PreserveStack,
            backend: Some(Arc::new(BackendPassConfig::from_target(target, context))),
        })
    }

    pub(super) fn prepare_abi(target: &dyn TargetMachine, context: &Context) -> Self {
        Self {
            stage: NativeStage::PrepareAbi,
            backend: Some(Arc::new(BackendPassConfig::from_target(target, context))),
        }
    }

    pub(super) fn for_target(
        target: &dyn TargetMachine,
        context: &Context,
        native_return: tir::NativeIdentity,
    ) -> Self {
        let mut cfg = BackendPassConfig::from_target(target, context);
        cfg.native_return = Some(native_return);
        Self {
            stage: NativeStage::Finalize,
            backend: Some(Arc::new(cfg)),
        }
    }
}

impl Pass for OpLoweringPass {
    fn name(&self) -> &'static str {
        match self.stage {
            NativeStage::LowerSwitches => "lower-switches",
            NativeStage::PrepareAbi => "prepare-native-abi",
            NativeStage::LowerStack => "lower-native-stack",
            NativeStage::PreserveStack => "preserve-native-frame",
            NativeStage::Finalize => "op-lowering",
        }
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        let mut compiled = CompiledPass::from_bitcode(generated::BITCODE, vec![self.stage as u32])?
            .with_extern_kinds(generated::extern_slots());
        if let Some(ref b) = self.backend {
            compiled = compiled.with_backend(b.clone());
        }
        Ok(compiled)
    }
}
