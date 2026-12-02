//! The one register notation: register slots as SSA ports, physical literals,
//! the assignment map, and the rules the machine-IR verifier enforces over them.
//!
//! Machine instructions have no textual form, so these build the IR directly
//! rather than through a `.tir` check.

use tir::attributes::AttributeValue;
use tir::backend::regalloc::RegClassId;
use tir::backend::{
    phys_attr, verify_machine_ir, RegAssignment, RegClassType, SymbolOpBuilder, ASSIGNMENT_ATTR,
    PINS_ATTR,
};
use tir::{Context, NewOp, Operation, TypeCheckError, ValueId};

use super::fixtures::ops::{AddTestOp, AddTestOpBuilder};
use super::fixtures::{asm_symbol, instr_info, r, r_high};

// `add rd, rs`: one destination slot and one source slot, both of class `R`,
// plus the implicit flag register the behavior writes.
static ADD_IMPLICIT: [tir::attributes::ImplicitReg; 1] = [tir::attributes::ImplicitReg {
    class: r(),
    index: 7,
    role: tir::attributes::AttributeRole::Def,
}];

instr_info!(AddTestOp, "add", &ADD_IMPLICIT);

fn value_of(context: &Context, class: RegClassId) -> ValueId {
    context
        .builder()
        .create_value(RegClassType::new(context, class), None)
        .id()
}

/// An `asm.symbol` holding one `add` in its body, built with whatever slots the
/// caller asks for.
struct Function {
    context: Context,
    symbol: tir::backend::SymbolOp,
    add: tir::OpHandle,
}

fn function(build: impl FnOnce(&Context, AddTestOpBuilder) -> AddTestOpBuilder) -> Function {
    let context = Context::with_default_dialects();
    AddTestOp::register_interfaces(&mut context.registry_mut());
    let add = build(&context, AddTestOpBuilder::new(&context)).build();
    let handle = add.handle().clone();
    let (symbol, _) = asm_symbol(&context, &[add.id()]);
    Function {
        context,
        symbol,
        add: handle,
    }
}

#[test]
fn def_use_reads_ports_and_leaves_physical_registers_out() {
    let f = function(|context, builder| {
        let source = value_of(context, r());
        builder
            .rs(source)
            .result_type(RegClassType::new(context, r()))
    });
    let regs = tir::backend::op_regs(&f.add);
    assert_eq!(regs.defs.len(), 1, "the destination slot is a result");
    assert_eq!(regs.uses.len(), 1, "the source slot is an operand");
    assert!(regs.phys_defs.is_empty());
    assert!(regs.phys_uses.is_empty());

    // The same instruction reading a register it names directly: no operand,
    // one physical read.
    let f = function(|context, builder| {
        builder
            .attr(
                tir::backend::USES_ATTR,
                AttributeValue::Array(vec![phys_attr((r(), 3))].into()),
            )
            .result_type(RegClassType::new(context, r()))
    });
    let regs = tir::backend::op_regs(&f.add);
    assert!(regs.uses.is_empty());
    assert_eq!(regs.phys_uses, vec![(r(), 3)]);

    // Execution additionally sees the register the behavior writes by path.
    let execution = tir::backend::execution_regs(&f.add);
    assert_eq!(execution.phys_defs, vec![(r(), 7)]);
}

fn function_with_assignment(
    build: impl FnOnce(&Context, AddTestOpBuilder) -> AddTestOpBuilder,
    assign: impl FnOnce(&tir::OpHandle) -> RegAssignment,
) -> Function {
    let context = Context::with_default_dialects();
    AddTestOp::register_interfaces(&mut context.registry_mut());
    let add = build(&context, AddTestOpBuilder::new(&context)).build();
    let handle = add.handle().clone();
    let assignment = assign(&handle);
    let builder = context.builder();
    let block = tir::BlockHandle::create(&context, vec![]);
    builder.insert(block.end(), add.id());
    let region = tir::RegionHandle::create(&context);
    region.add_block(block.id());
    let symbol = SymbolOpBuilder::new(&context)
        .body(region.id())
        .attr("name", AttributeValue::Str("f".into()))
        .attr(ASSIGNMENT_ATTR, assignment.to_attribute())
        .build();
    Function {
        context,
        symbol,
        add: handle,
    }
}

#[test]
fn cross_view_assignment_is_rejected() {
    let f = function_with_assignment(
        |context, builder| {
            let source = value_of(context, r());
            builder
                .rs(source)
                .result_type(RegClassType::new(context, r()))
        },
        |add| {
            let mut assignment = RegAssignment::default();
            assignment.insert(add.operands()[0], (r_high(), 0));
            assignment.insert(add.results()[0], (r(), 0));
            assignment
        },
    );
    let error = verify_machine_ir(&f.context, f.symbol.id()).expect_err("cross-view operand");
    assert!(
        format!("{error:?}").contains("different register view"),
        "{error:?}",
    );
}

#[test]
fn operand_without_a_register_class_is_rejected() {
    let f = function(|context, builder| {
        let source = context
            .builder()
            .create_value(tir::builtin::IntegerType::new(context, 32), None)
            .id();
        builder
            .rs(source)
            .result_type(RegClassType::new(context, r()))
    });
    let error = tir::check_types(&f.context).expect_err("class-less operand");
    let TypeCheckError::IllTyped { first, rest } = error else {
        panic!("expected a typing diagnostic, got {error:?}");
    };
    assert!(
        std::iter::once(first).chain(rest).any(|diagnostic| {
            diagnostic.operation == f.add.id && diagnostic.detail() == "signature"
        }),
        "the add operand must have a register type"
    );
}

#[test]
fn a_result_without_a_port_is_rejected() {
    let context = Context::with_default_dialects();
    AddTestOp::register_interfaces(&mut context.registry_mut());
    let (symbol, block) = asm_symbol(&context, &[]);
    let invalid = NewOp::new_dynamic(
        ("test", "add"),
        context.clone(),
        vec![value_of(&context, r())],
        vec![value_of(&context, r()), value_of(&context, r())],
        vec![],
        vec![],
    );
    invalid.insert(&context, block.end());
    let error = verify_machine_ir(&context, symbol.id()).expect_err("surplus result");
    assert!(
        format!("{error:?}").contains("expects 1 results, got 2"),
        "{error:?}"
    );
}

#[test]
fn assignment_missing_a_value_is_rejected() {
    let build = |context: &Context, builder: AddTestOpBuilder| {
        let source = value_of(context, r());
        builder
            .rs(source)
            .result_type(RegClassType::new(context, r()))
    };
    let total = function_with_assignment(build, |add| {
        let mut assignment = RegAssignment::default();
        for value in add.results().iter().chain(add.operands().iter()) {
            assignment.insert(*value, (r(), 0));
        }
        assignment
    });
    verify_machine_ir(&total.context, total.symbol.id()).expect("a total assignment verifies");

    // Drop the source's entry: the instruction still names it.
    let partial = function_with_assignment(build, |add| {
        let mut assignment = RegAssignment::default();
        assignment.insert(add.results()[0], (r(), 0));
        assignment
    });
    let error =
        verify_machine_ir(&partial.context, partial.symbol.id()).expect_err("partial assignment");
    assert!(
        format!("{error:?}").contains("no register in the assignment"),
        "{error:?}",
    );
}

#[test]
fn cross_view_pin_is_rejected() {
    let mut pins = std::collections::BTreeMap::new();
    pins.insert("rs".to_string(), phys_attr((r_high(), 0)));
    let f = function(|context, builder| {
        let source = value_of(context, r());
        builder
            .rs(source)
            .result_type(RegClassType::new(context, r()))
            .attr(PINS_ATTR, AttributeValue::Dict(Box::new(pins)))
    });

    let error = verify_machine_ir(&f.context, f.symbol.id()).expect_err("cross-view pin");
    assert!(
        format!("{error:?}").contains("is pinned to Rhigh[0]"),
        "{error:?}"
    );
}

#[test]
fn a_slot_holding_nothing_is_rejected() {
    let f = function(|context, builder| builder.result_type(RegClassType::new(context, r())));
    let error = verify_machine_ir(&f.context, f.symbol.id()).expect_err("empty slot");
    assert!(
        format!("{error:?}").contains("missing required operand 'rs'"),
        "{error:?}",
    );
}

#[test]
fn the_assignment_round_trips_through_the_text_form() {
    let context = Context::with_default_dialects();
    let mut assignment = RegAssignment::default();
    assignment.insert(ValueId::from_number(3), (r(), 1));
    assignment.insert(ValueId::from_number(7), (r(), 2));

    let mut printed = String::new();
    let mut formatter = tir::IRFormatter::new(&mut printed);
    assignment
        .to_attribute()
        .print(&mut formatter, &context)
        .expect("prints");
    assert_eq!(printed, "[%3:R[1], %7:R[2]]");

    context
        .registry_mut()
        .register_reg_classes(&super::fixtures::R_CLASSES);
    let mut parser = tir::parse::text::Parser::new(&printed);
    let parsed = parser
        .parse_attribute_value(&context)
        .expect("parses")
        .expect("an attribute");
    let symbol = SymbolOpBuilder::new(&context)
        .attr("name", AttributeValue::Str("f".into()))
        .attr(ASSIGNMENT_ATTR, parsed)
        .build();
    let read_back = RegAssignment::of_op(symbol.handle(), ASSIGNMENT_ATTR);
    assert_eq!(read_back, assignment);
}

fn riscv_context() -> (Context, Box<dyn tir::backend::TargetMachine>) {
    let target = tir::backend::select_target("riscv64", None, None).expect("riscv64 target");
    let context = Context::with_default_dialects();
    target.register_dialects(&context);
    (context, target)
}

fn print_module(module: &tir::builtin::ModuleOp) -> String {
    let mut out = String::new();
    let mut fmt = tir::IRFormatter::new(&mut out);
    module.print(&mut fmt).expect("prints module");
    out
}

fn riscv_pass_with_gprs(
    context: &Context,
    target: &dyn tir::backend::TargetMachine,
    allowed_gprs: &[u16],
) -> tir::backend::regalloc::RegisterAllocationPass {
    let info = target.register_info();
    let gpr = info.class("GPR").expect("GPR class");
    let reserved: Vec<tir::backend::PhysReg> = gpr
        .registers
        .iter()
        .copied()
        .filter(|idx| !allowed_gprs.contains(idx))
        .map(|idx| (gpr, idx))
        .collect();
    tir::backend::regalloc::RegisterAllocationPass::from_parts(
        context,
        info.classes,
        &reserved,
        &[],
        target.hardwired_zero_registers(),
        Some("riscv"),
        target.instruction_infos(),
    )
}

#[test]
fn invalid_spill_slot_and_group_alignment_are_rejected() {
    for (src, expected) in [
        (
            r#"
module {
  %f = func.func @bad(%0: !riscv.GPR) -> !riscv.GPR spill_slots [[%0:GPR, -1]] {
    func.return %0
  }
  module_end
}
"#,
            "negative or non-integer spill slot",
        ),
        (
            r#"
module {
  %f = func.func @bad_vrm2(%0: !riscv.VRM2) -> !riscv.VRM2 assignment [%0:VRM2[1]] {
    func.return %0
  }
  module_end
}
"#,
            "incompatible with class VRM2",
        ),
    ] {
        let (context, _) = riscv_context();
        let module =
            tir::parse::ir::parse_ir::<tir::builtin::ModuleOp>(&context, src).expect("parses");
        let err = verify_machine_ir(&context, module.id()).expect_err("must reject invalid IR");
        assert!(format!("{err:?}").contains(expected), "{err:?}");
    }
}

#[test]
fn unconfigured_regalloc_pass_returns_error() {
    let (context, _) = riscv_context();
    let src = r#"
module {
  %f = func.func @id(%0: !riscv.GPR) -> !riscv.GPR {
    func.return %0
  }
  module_end
}
"#;
    let module = tir::parse::ir::parse_ir::<tir::builtin::ModuleOp>(&context, src).expect("parses");
    let mut pm = tir::PassManager::new();
    pm.add_pass(tir::backend::regalloc::RegisterAllocationPass::new());
    let err = pm
        .run(&context, module.id())
        .expect_err("unconfigured pass must fail");
    assert!(
        matches!(err, tir::PassError::InvalidRuleSet(_)),
        "expected InvalidRuleSet, got {err:?}"
    );
}

#[test]
fn unsatisfiable_regalloc_leaves_ir_untouched() {
    let (context, target) = riscv_context();
    let src = r#"
module {
  %f = func.func @two_live(%0: !riscv.GPR, %1: !riscv.GPR) -> !riscv.GPR {
    %2 = riscv.add %0, %1 : !riscv.GPR
    func.return %2
  }
  module_end
}
"#;
    let module = tir::parse::ir::parse_ir::<tir::builtin::ModuleOp>(&context, src).expect("parses");
    let before = print_module(&module);
    let mut pm = tir::PassManager::new();
    pm.add_pass(riscv_pass_with_gprs(&context, target.as_ref(), &[10]));
    pm.run(&context, module.id())
        .expect_err("1 register cannot satisfy a 2-operand instruction");
    assert_eq!(print_module(&module), before);
}

#[test]
fn tiny_register_file_spills_and_reuses_slots() {
    let (context, target) = riscv_context();
    let src = r#"
module {
  %f = func.func @two_reg_spill(%a: !riscv.GPR, %b: !riscv.GPR, %c: !riscv.GPR) -> !riscv.GPR {
    %s1 = riscv.add %a, %b : !riscv.GPR
    %s2 = riscv.add %s1, %c : !riscv.GPR
    %d = riscv.add %s2, %s2 : !riscv.GPR
    %e = riscv.add %d, %s2 : !riscv.GPR
    %f1 = riscv.add %e, %d : !riscv.GPR
    %out = riscv.add %f1, %s2 : !riscv.GPR
    func.return %out
  }
  module_end
}
"#;
    let module = tir::parse::ir::parse_ir::<tir::builtin::ModuleOp>(&context, src).expect("parses");
    let mut pm = tir::PassManager::new();
    pm.add_pass(riscv_pass_with_gprs(&context, target.as_ref(), &[10, 11]));
    pm.run(&context, module.id())
        .expect("2 registers suffice with spilling");
    verify_machine_ir(&context, module.id()).expect("allocated IR verifies");
    let func_op = super::fixtures::module_ops(&context, module.id())
        .into_iter()
        .find_map(|id| context.get_op(id).as_op::<tir::func::FuncOp>())
        .expect("func");
    let spills = tir::backend::spill_slots_of(func_op.handle()).expect("valid spill slots");
    assert!(
        spills.len() >= 2,
        "expected multiple spills, got {spills:?}"
    );
    let max_slot = spills.iter().map(|&(_, s)| s).max().unwrap_or(0) as usize;
    assert!(
        max_slot + 1 < spills.len(),
        "non-overlapping spills should reuse a stack slot: {spills:?}"
    );

    let printed = print_module(&module);
    let (rt_ctx, _) = riscv_context();
    let rt_mod =
        tir::parse::ir::parse_ir::<tir::builtin::ModuleOp>(&rt_ctx, &printed).expect("round-trips");
    verify_machine_ir(&rt_ctx, rt_mod.id()).expect("round-tripped module verifies");
}

#[test]
fn explicit_physical_reg_def_blocks_overlapping_live_value() {
    let (context, target) = riscv_context();
    let src = r#"
module {
  %f = func.func @explicit_def(%x: !riscv.GPR) -> !riscv.GPR {
    riscv.addi {rd = GPR[10], rs1 = GPR[0], imm = 1}
    %y = riscv.add %x, %x : !riscv.GPR
    func.return %y
  }
  module_end
}
"#;
    let module = tir::parse::ir::parse_ir::<tir::builtin::ModuleOp>(&context, src).expect("parses");
    let mut pm = tir::PassManager::new();
    pm.add_pass(riscv_pass_with_gprs(&context, target.as_ref(), &[10, 11]));
    pm.run(&context, module.id()).expect("allocates");
    verify_machine_ir(&context, module.id()).expect("verifies");
    let func_op = super::fixtures::module_ops(&context, module.id())
        .into_iter()
        .find_map(|id| context.get_op(id).as_op::<tir::func::FuncOp>())
        .expect("func");
    let x_val = func_op.parameters()[0].id();
    let asgn = RegAssignment::of_op(func_op.handle(), ASSIGNMENT_ATTR);
    let (_, idx) = asgn.get(x_val).expect("%x assigned a register");
    assert_ne!(idx, 10, "%x live across rd = GPR[10] must not use GPR[10]");
}
