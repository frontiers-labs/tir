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
        let mut phys_reg_attrs: Vec<(&'static str, u16, i64)> = Vec::new();
        for info in classes {
            let id = RegClassId::new(info);
            for &index in info.registers {
                if !phys_reg_attrs
                    .iter()
                    .any(|&(c, i, _)| c == info.name && i == index)
                {
                    let handle = context.encode_attribute(phys_attr((id, index)));
                    phys_reg_attrs.push((info.name, index, handle));
                }
            }
        }
        for &(class_name, index) in hardwired_zeros {
            if !phys_reg_attrs
                .iter()
                .any(|&(c, i, _)| c == class_name && i == index)
                && let Some(info) = classes.iter().find(|c| c.name == class_name)
            {
                let handle = context.encode_attribute(phys_attr((RegClassId::new(info), index)));
                phys_reg_attrs.push((class_name, index, handle));
            }
        }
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
