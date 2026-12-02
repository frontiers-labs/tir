use tir::{Context, Executable, OpId, Pass, PassError};
use tir_egglog::SeedValue;

use crate::backend::regalloc::{RegClassId, RegClassInfo};
use crate::backend::registers::{RegClassType, phys_attr};

/// Synthesized Egglog refinement instruction selection pass.
///
/// Configured per-target with the compiled TEGG executable builder, active
/// subtarget features, interned register-class `TypeId`s, and physical
/// register attribute handles for hardwired-zero registers.
#[derive(Default)]
pub struct InstructionSelectPass {
    build: Option<fn(OpId) -> Executable>,
    features: Vec<&'static str>,
    reg_classes: Vec<(&'static str, u32)>,
    phys_reg_attrs: Vec<(&'static str, u16, i64)>,
}

impl InstructionSelectPass {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn for_target(
        context: &Context,
        build: fn(OpId) -> Executable,
        features: Vec<&'static str>,
        classes: &'static [RegClassInfo],
        hardwired_zeros: &'static [(&'static str, u16)],
    ) -> Self {
        let reg_classes = classes
            .iter()
            .map(|class| {
                let id = RegClassId::new(class);
                (class.name, RegClassType::new(context, id).number())
            })
            .collect();
        let phys_reg_attrs = hardwired_zeros
            .iter()
            .filter_map(|&(class_name, index)| {
                let info = classes.iter().find(|c| c.name == class_name)?;
                let handle = context.encode_attribute(phys_attr((RegClassId::new(info), index)));
                Some((class_name, index, handle))
            })
            .collect();
        Self {
            build: Some(build),
            features,
            reg_classes,
            phys_reg_attrs,
        }
    }
}

crate::register_pass!(InstructionSelectPass, "instruction-select");

impl Pass for InstructionSelectPass {
    fn name(&self) -> &'static str {
        "instruction-select"
    }

    fn schedule(&self, root: OpId) -> Result<Executable, PassError> {
        let Some(build) = self.build else {
            return Ok(Executable::empty());
        };
        let mut exec = build(root);
        for &feature in &self.features {
            exec = exec.seed_input("Feature", &[SeedValue::string(feature)]);
        }
        for &(class, ty) in &self.reg_classes {
            exec = exec.seed_input(
                "RegClassTy",
                &[SeedValue::string(class), SeedValue::int(i64::from(ty))],
            );
        }
        for &(class, index, handle) in &self.phys_reg_attrs {
            exec = exec.seed_input(
                "PhysRegAttr",
                &[
                    SeedValue::string(class),
                    SeedValue::int(i64::from(index)),
                    SeedValue::int(handle),
                ],
            );
        }
        Ok(exec)
    }
}
