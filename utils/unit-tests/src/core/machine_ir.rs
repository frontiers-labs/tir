//! The one register notation: register slots as SSA ports, physical literals,
//! the assignment map, and the rules the machine-IR verifier enforces over them.
//!
//! Machine instructions have no textual form, so these build the IR directly
//! rather than through a `.tir` check.

use tir::backend::regalloc::RegClassId;
use tir::backend::{
    phys_expr, verify_machine_ir, ImplicitReg, RegAssignment, RegClassType, RegRole,
    SymbolOpBuilder, ASSIGNMENT_KEY, PINS_KEY, SLOT_PIN_TERM, USES_KEY,
};
use tir::{Context, ExprView, InsertionPoint, NewOp, Operation, TypeCheckError, ValueId};

use super::fixtures::ops::{AddTestOp, AddTestOpBuilder};
use super::fixtures::{asm_symbol, instr_info, r, r_high};

// `add rd, rs`: one destination slot and one source slot, both of class `R`,
// plus the implicit flag register the behavior writes.
static ADD_IMPLICIT: [ImplicitReg; 1] = [ImplicitReg {
    class: r(),
    index: 7,
    role: RegRole::Def,
}];

instr_info!(AddTestOp, "add", &ADD_IMPLICIT);

fn machine_context() -> Context {
    let context = Context::with_default_dialects();
    {
        let mut reg = context.registry_mut();
        reg.register_reg_classes(&super::fixtures::R_CLASSES);
        reg.register_reg_classes(std::slice::from_ref(&super::fixtures::R_HIGH_CLASS));
    }
    context
}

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
    let context = machine_context();
    let add = build(&context, AddTestOpBuilder::new(&context)).build(InsertionPoint::Root);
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
            .val(source)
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
        let uses = context.expr(ExprView::List(Box::new([phys_expr(context, (r(), 3))])));
        builder
            .meta(USES_KEY, uses)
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
    let context = machine_context();
    let add = build(&context, AddTestOpBuilder::new(&context)).build(InsertionPoint::Root);
    let handle = add.handle().clone();
    let assignment = assign(&handle);
    let builder = context.builder();
    let block = tir::BlockHandle::create(&context, vec![]);
    builder.insert(block.end(), add.id());
    let region = tir::RegionHandle::create(&context);
    region.add_block(block.id());
    let symbol = SymbolOpBuilder::new(&context)
        .str("f")
        .region(region.id())
        .meta(ASSIGNMENT_KEY, assignment.to_expr(&context))
        .build(InsertionPoint::Root);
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
                .val(source)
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
            .val(source)
            .result_type(RegClassType::new(context, r()))
    });
    let error = tir::check_types(&f.context).expect_err("class-less operand");
    let TypeCheckError::IllTyped { first, rest } = error else {
        panic!("expected a typing diagnostic, got {error:?}");
    };
    assert!(
        std::iter::once(first)
            .chain(rest)
            .any(|diagnostic| diagnostic.operation == f.add.id),
        "the add operand must have a register type"
    );
}

#[test]
fn a_result_without_a_port_is_rejected() {
    let context = machine_context();
    let (symbol, block) = asm_symbol(&context, &[]);
    let rs = context.expr(ExprView::Val(value_of(&context, r())));
    let invalid = NewOp::new::<AddTestOp>(
        vec![rs],
        vec![value_of(&context, r()), value_of(&context, r())],
        vec![],
    );
    invalid.insert(&context, block.end());
    let error = tir::check_types(&context).expect_err("surplus result");
    let TypeCheckError::IllTyped { .. } = error else {
        panic!("expected typing diagnostic, got {error:?}");
    };
    let _ = symbol;
}

#[test]
fn assignment_missing_a_value_is_rejected() {
    let build = |context: &Context, builder: AddTestOpBuilder| {
        let source = value_of(context, r());
        builder
            .val(source)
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
    let f = function(|context, builder| {
        let source = value_of(context, r());
        let slot = context.expr(ExprView::String(context.intern("rs")));
        let pin_entry = context.expr(ExprView::Term {
            name: context.intern(SLOT_PIN_TERM),
            args: Box::new([slot, phys_expr(context, (r_high(), 0))]),
        });
        let pins = context.expr(ExprView::List(Box::new([pin_entry])));
        builder
            .val(source)
            .result_type(RegClassType::new(context, r()))
            .meta(PINS_KEY, pins)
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
    let error = tir::check_types(&f.context).expect_err("empty slot");
    assert!(format!("{error:?}").contains("IllTyped"), "{error:?}",);
}

#[test]
fn the_assignment_round_trips_through_expr_metadata() {
    let context = machine_context();
    let mut assignment = RegAssignment::default();
    assignment.insert(ValueId::from_number(3), (r(), 1));
    assignment.insert(ValueId::from_number(7), (r(), 2));

    let expr = assignment.to_expr(&context);
    let region = tir::RegionHandle::create(&context);
    let symbol = SymbolOpBuilder::new(&context)
        .str("f")
        .region(region.id())
        .meta(ASSIGNMENT_KEY, expr)
        .build(InsertionPoint::Root);
    let read_back = RegAssignment::of_op(symbol.handle(), ASSIGNMENT_KEY);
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
builtin.module({
  %f = func.func("bad", !riscv.GPR, {
  ^bb0(%0: !riscv.GPR):
    func.return(some(%0), [])
  }) : !fn<(!riscv.GPR) -> !riscv.GPR> @{spill_slots = [#asm.spill_slot(%0, -1)]}
  builtin.module_end
})
"#,
            "negative spill slot",
        ),
        (
            r#"
builtin.module({
  %f = func.func("bad_vrm2", !riscv.VRM2, {
  ^bb0(%0: !riscv.VRM2):
    func.return(some(%0), [])
  }) : !fn<(!riscv.VRM2) -> !riscv.VRM2> @{assignment = [#asm.reg_assign(%0, #asm.phys_reg("riscv", "VRM2", 1))]}
  builtin.module_end
})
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
builtin.module({
  %f = func.func("id", !riscv.GPR, {
  ^bb0(%0: !riscv.GPR):
    func.return(some(%0), [])
  }) : !fn<(!riscv.GPR) -> !riscv.GPR>
  builtin.module_end
})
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
#[ignore = "IR migration: Graphlog regalloc pass materialization pending"]
fn unsatisfiable_regalloc_leaves_ir_untouched() {
    let (context, target) = riscv_context();
    let src = r#"
builtin.module({
  %f = func.func("two_live", !riscv.GPR, {
  ^bb0(%0: !riscv.GPR, %1: !riscv.GPR):
    %2 = riscv.add(%0, %1) : !riscv.GPR
    func.return(some(%2), [])
  }) : !fn<(!riscv.GPR, !riscv.GPR) -> !riscv.GPR>
  builtin.module_end
})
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
#[ignore = "IR migration: Graphlog regalloc pass materialization pending"]
fn tiny_register_file_spills_and_reuses_slots() {
    let (context, target) = riscv_context();
    let src = r#"
builtin.module({
  %f = func.func("two_reg_spill", !riscv.GPR, {
  ^bb0(%a: !riscv.GPR, %b: !riscv.GPR, %c: !riscv.GPR):
    %s1 = riscv.add(%a, %b) : !riscv.GPR
    %s2 = riscv.add(%s1, %c) : !riscv.GPR
    %d = riscv.add(%s2, %s2) : !riscv.GPR
    %e = riscv.add(%d, %s2) : !riscv.GPR
    %f1 = riscv.add(%e, %d) : !riscv.GPR
    %out = riscv.add(%f1, %s2) : !riscv.GPR
    func.return(some(%out), [])
  }) : !fn<(!riscv.GPR, !riscv.GPR, !riscv.GPR) -> !riscv.GPR>
  builtin.module_end
})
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
#[ignore = "IR migration: Graphlog regalloc pass materialization pending"]
fn explicit_physical_reg_def_blocks_overlapping_live_value() {
    let (context, target) = riscv_context();
    let src = r#"
builtin.module({
  %f = func.func("explicit_def", !riscv.GPR, {
  ^bb0(%x: !riscv.GPR):
    riscv.addi(#asm.phys_reg("riscv", "GPR", 10), #asm.phys_reg("riscv", "GPR", 0), 1)
    %y = riscv.add(%x, %x) : !riscv.GPR
    func.return(some(%y), [])
  }) : !fn<(!riscv.GPR) -> !riscv.GPR>
  builtin.module_end
})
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
    let asgn = RegAssignment::of_op(func_op.handle(), ASSIGNMENT_KEY);
    let (_, idx) = asgn.get(x_val).expect("%x assigned a register");
    assert_ne!(idx, 10, "%x live across rd = GPR[10] must not use GPR[10]");
}
