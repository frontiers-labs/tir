//! Verification of machine IR.

use tir::expr::ExprView;
use tir::{BlockId, Context, Error, OpHandle, OpId, ValueId};

use crate::backend::regalloc::RegClassId;
use crate::backend::registers::{
    ASSIGNMENT_KEY, PINS_KEY, RegAssignment, RegRole, SPILL_SLOTS_KEY, register_operand, slot_pin,
    spill_slots_of, value_class,
};
use crate::backend::{ParallelCopyOp, SymbolOp};

/// Verify the machine IR under `root`.
pub fn verify_machine_ir(context: &Context, root: OpId) -> Result<(), Error> {
    crate::verify_state_forks(context, root)?;
    let view = context.view();
    let mut stack = vec![root];
    while let Some(op_id) = stack.pop() {
        if !view.has_operation(op_id) {
            continue;
        }
        let op = context.get_op(op_id);
        verify_instruction_ports(context, &op)?;
        verify_state_operands(context, &op)?;
        verify_slot_pins(context, &op)?;
        let symbol = op.is::<SymbolOp>();
        let func = op.is::<crate::func::FuncOp>();
        if symbol || func {
            verify_assignment(context, &op, symbol)?;
        }
        for region in op.regions().iter().copied() {
            for block in context.get_region(region).iter() {
                if symbol {
                    crate::backend::verify_block_order(context, &block)?;
                }
                stack.extend(block.op_ids());
            }
        }
    }
    Ok(())
}

fn verify_state_operands(context: &Context, op: &OpHandle) -> Result<(), Error> {
    let view = context.view();
    for value in op.state_operands().iter().copied() {
        if !view.has_value(value) {
            continue;
        }
        let defined = match view.get_value(value).defining_op() {
            Some(def) => view.has_operation(def),
            None => view.is_block_argument(value),
        };
        if !defined {
            return Err(Error::VerificationError(format!(
                "{} observes %{}, a memory state nothing defines",
                op.name().as_str(),
                value.number(),
            )));
        }
    }
    Ok(())
}

fn verify_instruction_ports(context: &Context, op: &OpHandle) -> Result<(), Error> {
    let view = context.view();
    for value in op.operands().iter().chain(op.results().iter()) {
        if !view.has_value(*value) {
            return Err(Error::VerificationError(format!(
                "{} names %{}, which no longer exists",
                op.name().as_str(),
                value.number(),
            )));
        }
    }
    let Some(instruction) = op
        .clone()
        .as_interface::<dyn crate::backend::MachineInstruction>()
    else {
        return Ok(());
    };
    instruction.verify_immediates(context)?;
    if op.value_operands().is_empty()
        && op.value_results().is_empty()
        && let Some(syntax) = instruction.info().asm
    {
        for step in syntax.parse {
            if let crate::backend::asm_desc::ParseStep::Register(name, expected, _) = step {
                let (class, index) = register_operand(op, name).ok_or(Error::ExpectedType)?;
                if !compatible_register(class, index, *expected) {
                    return Err(Error::ExpectedType);
                }
            }
        }
    }
    Ok(())
}

fn verify_assignment(context: &Context, op: &OpHandle, is_symbol: bool) -> Result<(), Error> {
    if op.meta_value(ASSIGNMENT_KEY).is_none() && op.meta_value(SPILL_SLOTS_KEY).is_none() {
        return Ok(());
    }
    let assignment = RegAssignment::of_op(op, ASSIGNMENT_KEY);
    verify_views(context, &assignment)?;
    let mut spills = spill_slots_of(op)?;
    spills.sort_unstable_by_key(|&(v, _)| v);
    for pair in spills.windows(2) {
        if pair[0].0 == pair[1].0 {
            return Err(Error::VerificationError(format!(
                "%{} appears twice in '{SPILL_SLOTS_KEY}'",
                pair[0].0.number(),
            )));
        }
    }
    for &(value, _) in &spills {
        if assignment.get(value).is_some() {
            return Err(Error::VerificationError(format!(
                "%{} appears in both '{ASSIGNMENT_KEY}' and '{SPILL_SLOTS_KEY}'",
                value.number(),
            )));
        }
    }
    let is_spilled = |v: ValueId| spills.binary_search_by_key(&v, |&(k, _)| k).is_ok();
    let owner_name = match op.field_view("sym_name").or_else(|| op.field_view("name")) {
        Some(ExprView::String(sym)) => context.resolve(sym),
        _ => String::new(),
    };
    let blocks = container_blocks(context, op, is_symbol);
    let view = context.view();
    for block_id in blocks {
        let block = context.get_block(block_id);
        for arg in block.arguments() {
            let value = arg.id();
            if value_class(context, value).is_some()
                && assignment.get(value).is_none()
                && !is_spilled(value)
            {
                return Err(Error::VerificationError(format!(
                    "%{} has no register or spill slot in '{owner_name}'",
                    value.number(),
                )));
            }
        }
        for op_id in block.op_ids() {
            let inst = context.get_op(op_id);
            let is_pcopy = inst.is::<ParallelCopyOp>();
            for value in inst.value_results() {
                if value_class(context, value).is_none() {
                    continue;
                }
                if assignment.get(value).is_none() && !(is_pcopy && is_spilled(value)) {
                    return Err(Error::VerificationError(format!(
                        "%{} has no register in the assignment of '{owner_name}'",
                        value.number(),
                    )));
                }
            }
            let succ_slots: Vec<usize> = view
                .op_successors(op_id)
                .into_iter()
                .flat_map(|(_, slots)| slots)
                .collect();
            for (slot, value) in inst.operands().into_iter().enumerate() {
                if value_class(context, value).is_none() {
                    continue;
                }
                let ok = assignment.get(value).is_some()
                    || ((is_pcopy || succ_slots.contains(&slot)) && is_spilled(value));
                if !ok {
                    return Err(Error::VerificationError(format!(
                        "%{} has no register in the assignment of '{owner_name}'",
                        value.number(),
                    )));
                }
            }
        }
    }
    Ok(())
}

fn container_blocks(context: &Context, op: &OpHandle, is_symbol: bool) -> Vec<BlockId> {
    if is_symbol {
        return crate::backend::symbol_body_blocks(context, &context.get_op(op.id));
    }
    let Some(&region) = op.regions().first() else {
        return Vec::new();
    };
    context.get_region(region).iter().map(|b| b.id()).collect()
}

fn verify_slot_pins(context: &Context, op: &OpHandle) -> Result<(), Error> {
    if op.meta_value(PINS_KEY).is_none() {
        return Ok(());
    }
    let Some(schema) = op.schema() else {
        return Ok(());
    };
    for (port, expr) in schema.desc.operands.iter().zip(op.expr_operands()) {
        if let ExprView::Val(value) = context.view().expr(expr)
            && let (Some((class, index)), Some(actual)) =
                (slot_pin(op, port.name), value_class(context, value))
            && !compatible_register(class, index, actual)
        {
            return Err(Error::VerificationError(format!(
                "value %{} is pinned to {}[{index}], incompatible with class {}",
                value.number(),
                class.name(),
                actual.name(),
            )));
        }
    }
    if let Some(instruction) = op
        .clone()
        .as_interface::<dyn crate::backend::MachineInstruction>()
    {
        let def_names = instruction
            .info()
            .register_operands
            .iter()
            .filter(|(_, role)| matches!(role, RegRole::Def | RegRole::ReadWrite))
            .map(|(name, _)| *name);
        for (value, slot_name) in op.value_results().into_iter().zip(def_names) {
            if let (Some((class, index)), Some(actual)) =
                (slot_pin(op, slot_name), value_class(context, value))
                && !compatible_register(class, index, actual)
            {
                return Err(Error::VerificationError(format!(
                    "value %{} is pinned to {}[{index}], incompatible with class {}",
                    value.number(),
                    class.name(),
                    actual.name(),
                )));
            }
        }
    }
    Ok(())
}

fn verify_views(context: &Context, assignment: &RegAssignment) -> Result<(), Error> {
    for (value, (class, index)) in assignment.iter() {
        let Some(value_class) = value_class(context, value) else {
            continue;
        };
        if !same_view(class, value_class) {
            return Err(Error::VerificationError(format!(
                "%{} of class {} is pinned to {}[{}], a different register view",
                value.number(),
                value_class.name(),
                class.name(),
                index,
            )));
        }
        if !compatible_register(class, index, value_class) {
            return Err(Error::VerificationError(format!(
                "%{} of class {} is assigned to {}[{}], incompatible with class {}",
                value.number(),
                value_class.name(),
                class.name(),
                index,
                value_class.name(),
            )));
        }
    }
    Ok(())
}

fn compatible_register(class: RegClassId, index: u16, expected: RegClassId) -> bool {
    same_view(class, expected)
        && expected.contains(index)
        && class.group_width.max(1) == expected.group_width.max(1)
}

fn same_view(a: RegClassId, b: RegClassId) -> bool {
    a.file() == b.file() && a.view.bit_offset == b.view.bit_offset
}
