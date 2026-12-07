//! The dependence DAG of a machine block: value edges, register-resource
//! edges, and the orders they admit.
//!
//! Machine instructions have no textual form, so these build the IR directly
//! rather than through a `.tir` check.

use tir::backend::dependence::Dependences;
use tir::backend::regalloc::{RegClassId, RegClassInfo};
use tir::backend::{
    phys_expr, verify_machine_ir, ImplicitReg, RegAssignment, RegClassType, RegRole, SymbolOp,
    CLOBBERS_KEY,
};
use tir::{BlockHandle, Context, ExprView, InsertionPoint, OpId, Operation, ValueId};

use super::fixtures::ops::{
    DefOp, DefOpBuilder, ReadFlagsOp, ReadFlagsOpBuilder, SetFlagsOp, SetFlagsOpBuilder,
};
use super::fixtures::{asm_symbol, instr_info, r, reg_class};

/// The one-register flag file the test opcodes touch implicitly, standing for
/// x86 `EFLAGS`.
static F_CLASSES: [RegClassInfo; 1] = [reg_class("F", "F", &[0], 1, 0, false)];

const fn f() -> RegClassId {
    RegClassId::new(&F_CLASSES[0])
}

static WRITES_FLAGS: [ImplicitReg; 1] = [ImplicitReg {
    class: f(),
    index: 0,
    role: RegRole::Def,
}];

static READS_FLAGS: [ImplicitReg; 1] = [ImplicitReg {
    class: f(),
    index: 0,
    role: RegRole::Use,
}];

instr_info!(DefOp, "def", &[]);
instr_info!(SetFlagsOp, "set_flags", &WRITES_FLAGS);
instr_info!(ReadFlagsOp, "read_flags", &READS_FLAGS);

fn context() -> Context {
    let context = Context::with_default_dialects();
    {
        let mut registry = context.registry_mut();
        registry.register_reg_classes(&super::fixtures::R_CLASSES);
        registry.register_reg_classes(&F_CLASSES);
    }
    context
}

fn result_of(context: &Context, op: OpId) -> ValueId {
    context.get_op(op).results()[0]
}

fn def_reg(context: &Context) -> (OpId, ValueId) {
    let op = DefOpBuilder::new(context)
        .result_type(RegClassType::new(context, r()))
        .build(InsertionPoint::Root)
        .id();
    (op, result_of(context, op))
}

fn flag_def(context: &Context, source: ValueId) -> OpId {
    let rs = context.expr(ExprView::Val(source));
    SetFlagsOpBuilder::new(context)
        .option(Some(rs))
        .result_type(RegClassType::new(context, r()))
        .build(InsertionPoint::Root)
        .id()
}

fn flag_use(context: &Context, source: ValueId) -> OpId {
    let rs = context.expr(ExprView::Val(source));
    ReadFlagsOpBuilder::new(context)
        .option(Some(rs))
        .result_type(RegClassType::new(context, r()))
        .build(InsertionPoint::Root)
        .id()
}

fn graph(context: &Context, block: &BlockHandle, assignment: &RegAssignment) -> Dependences {
    Dependences::of_ops(context, &block.op_ids(), assignment)
}

/// `def -> %v` and `set_flags %v`, laid out in the order asked for.
struct DefinitionAndRead {
    symbol: SymbolOp,
    block: BlockHandle,
    define: OpId,
    read: OpId,
    value: ValueId,
}

fn definition_and_read(context: &Context, definition_first: bool) -> DefinitionAndRead {
    let (define, value) = def_reg(context);
    let read = flag_def(context, value);
    let order = if definition_first {
        [define, read]
    } else {
        [read, define]
    };
    let (symbol, block) = asm_symbol(context, &order);
    DefinitionAndRead {
        symbol,
        block,
        define,
        read,
        value,
    }
}

#[test]
fn a_register_read_must_follow_its_definition() {
    let context = context();

    let early = definition_and_read(&context, false);
    let error =
        verify_machine_ir(&context, early.symbol.id()).expect_err("use precedes its definition");
    assert!(
        error
            .to_string()
            .contains(&format!("%{}", early.value.number())),
        "the error names the value read too early: {error}",
    );

    let ordered = definition_and_read(&context, true);
    verify_machine_ir(&context, ordered.symbol.id()).expect("definition precedes its use");
}

#[test]
fn implicit_flag_registers_are_edges() {
    let context = context();
    let (define, value) = def_reg(&context);
    let compare = flag_def(&context, value);
    let reader = flag_use(&context, value);
    let clobber = flag_def(&context, value);
    let (_, block) = asm_symbol(&context, &[define, compare, reader, clobber]);

    let graph = graph(&context, &block, &RegAssignment::default());
    assert_eq!(
        graph.predecessors(2),
        [0, 1],
        "the reader follows its definer"
    );
    assert_eq!(
        graph.predecessors(3),
        [0, 1, 2],
        "a second definer follows the read of the first",
    );
}

#[test]
fn linearize_pulls_a_definition_before_its_use() {
    let context = context();
    let reversed = definition_and_read(&context, false);

    let graph = graph(&context, &reversed.block, &RegAssignment::default());
    assert_eq!(
        graph.linearize().expect("the edges form a DAG"),
        vec![reversed.define, reversed.read],
    );
}

#[test]
fn every_shuffled_order_respects_the_edges() {
    let context = context();
    let (define, value) = def_reg(&context);
    let compare = flag_def(&context, value);
    let reader = flag_use(&context, value);
    let (spare, _) = def_reg(&context);
    let (_, block) = asm_symbol(&context, &[define, compare, reader, spare]);

    let ops = block.op_ids();
    let graph = graph(&context, &block, &RegAssignment::default());
    for seed in 0..8 {
        let order = graph.shuffle(seed).expect("the edges form a DAG");
        assert_eq!(order.len(), ops.len());
        let position = |op: OpId| order.iter().position(|&other| other == op).unwrap();
        assert!(position(define) < position(compare), "seed {seed}");
        assert!(position(compare) < position(reader), "seed {seed}");
    }
}

#[test]
fn an_assignment_makes_values_register_resources() {
    let context = context();
    let (first, a) = def_reg(&context);
    let read = flag_def(&context, a);
    let (second, _) = def_reg(&context);
    let (_, block) = asm_symbol(&context, &[first, read, second]);

    let b = result_of(&context, second);
    let mut assignment = RegAssignment::default();
    assignment.insert(a, (r(), 0));
    assignment.insert(b, (r(), 0));

    let graph = graph(&context, &block, &assignment);
    assert_eq!(
        graph.predecessors(2),
        [0, 1],
        "the second definition follows the first and its reader",
    );
}

#[test]
fn clobbers_are_edges() {
    let context = context();
    let (define, value) = def_reg(&context);
    let rs = context.expr(ExprView::Val(value));
    let clobber_list = context.expr(ExprView::List(Box::new([phys_expr(&context, (f(), 0))])));
    let barrier = SetFlagsOpBuilder::new(&context)
        .option(Some(rs))
        .result_type(RegClassType::new(&context, r()))
        .meta(CLOBBERS_KEY, clobber_list)
        .build(InsertionPoint::Root)
        .id();
    let reader = flag_use(&context, value);
    let (_, block) = asm_symbol(&context, &[define, barrier, reader]);

    let graph = graph(&context, &block, &RegAssignment::default());
    assert_eq!(
        graph.predecessors(2),
        [0, 1],
        "the reader follows the clobber"
    );
}

#[test]
fn reused_spill_slots_are_dependence_edges() {
    let context = context();
    let (first, a) = def_reg(&context);
    let read = flag_def(&context, a);
    let (second, b) = def_reg(&context);
    let (_, block) = asm_symbol(&context, &[first, read, second]);

    let graph = Dependences::of_ops_with_spills(
        &context,
        &block.op_ids(),
        &RegAssignment::default(),
        &[(a, 0), (b, 0)],
    );
    assert_eq!(
        graph.predecessors(2),
        [0, 1],
        "reusing stack slot 0 orders the second definition after the first and its reader",
    );
}
