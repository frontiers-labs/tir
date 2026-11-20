//! Memory optimization pass executed in CDSL (`core/defs/passes/memopt.cdsl`).

use crate::builtin::{FloatType, IntegerType};
use crate::{Context, DataLayout, OpId, Pass, PassError, TypeId};

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/memopt.rs"));
}

#[derive(Clone, Default)]
pub struct MemoryOptPass;

impl MemoryOptPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(MemoryOptPass, "memopt");

fn rule_err(error: impl std::fmt::Display) -> PassError {
    PassError::InvalidRuleSet(error.to_string())
}

fn byte_exact_layout(
    context: &Context,
    layout: Option<&DataLayout>,
    ty: TypeId,
) -> Option<(i64, i64)> {
    let (size_bits, align_bits) = if let Some(layout) = layout {
        let info = layout.layout_of(ty)?;
        (info.size, info.align)
    } else if let Some(int) = IntegerType::view(context, ty) {
        let w = int.width();
        (w, w)
    } else {
        let float = FloatType::view(context, ty)?;
        let w = u64::from(float.bit_width());
        (w, w)
    };
    if size_bits == 0 || size_bits % 8 != 0 || align_bits == 0 || align_bits % 8 != 0 {
        return None;
    }
    Some((
        i64::try_from(size_bits / 8).ok()?,
        i64::try_from(align_bits / 8).ok()?,
    ))
}

impl Pass for MemoryOptPass {
    fn name(&self) -> &'static str {
        "memopt"
    }

    fn run(
        &mut self,
        root: OpId,
        context: &Context,
        _analyses: &crate::analysis::AnalysisManager,
    ) -> Result<(), PassError> {
        let layout = DataLayout::for_op(context, root);
        let type_layouts: Vec<(i64, i64, i64)> = context
            .types_where(|_| true)
            .into_iter()
            .filter_map(|ty| {
                let (size, align) = byte_exact_layout(context, layout.as_ref(), ty)?;
                Some((i64::from(ty.number()), size, align))
            })
            .collect();
        let mut engine = context.egraph();
        let mut program =
            generated::Program::load_local(engine.database_mut(), &[]).map_err(rule_err)?;
        program
            .insert_mem_root((generated::OperationId::from_raw(root.number()),))
            .map_err(rule_err)?;
        for entry in type_layouts {
            program.insert_type_layout(entry).map_err(rule_err)?;
        }
        program.transform().map_err(rule_err)?;
        program.rebuild().map_err(rule_err)?;
        Ok(())
    }
}
