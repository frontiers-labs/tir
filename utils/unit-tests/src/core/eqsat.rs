use tir::{
    builtin::{ops, ModuleOp},
    func::FuncOp,
    passes::EqSatPass,
    Context, OpId, Operation, Pass, PassError, PassManager, Symbol,
};

use super::fixtures::{module_ops, parse_in};

#[allow(dead_code, unused_imports)]
mod test_ops {
    include!(concat!(env!("OUT_DIR"), "/eqsat_ops.rs"));
}

#[allow(dead_code)]
mod rules {
    include!(concat!(env!("OUT_DIR"), "/eqsat_test_program.rs"));
}

#[allow(dead_code)]
pub(super) mod replace_rules {
    include!(concat!(env!("OUT_DIR"), "/replace_test_program.rs"));
}

use test_ops::{DeferredAddOp, DeferredXOrOp, KeepLeftOp};

tir::dialect! {
    RewriteTestDialect {
        name: "test",
        operations: [KeepLeftOp, DeferredAddOp, DeferredXOrOp],
        types: [],
    }
}

fn replace_uses(context: &Context, old: tir::ValueId, new: tir::ValueId) {
    let mut db = context.database_mut();
    let mut program = replace_rules::Program::load_local(&mut db, &[]).unwrap();
    program
        .insert_replace_use((
            replace_rules::ValueId::from_raw(old.number()),
            replace_rules::ValueId::from_raw(new.number()),
        ))
        .unwrap();
    program.replace_uses().unwrap();
    program.rebuild().unwrap();
}

pub(super) fn erase_op(context: &Context, op: OpId) {
    let mut db = context.database_mut();
    let mut program = replace_rules::Program::load_local(&mut db, &[]).unwrap();
    program
        .insert_erase_op((replace_rules::OperationId::from_raw(op.number()),))
        .unwrap();
    program.erase_ops().unwrap();
    program.rebuild().unwrap();
}

struct LowerTestArithmetic;

impl Pass for LowerTestArithmetic {
    fn name(&self) -> &'static str {
        "lower-test-arithmetic"
    }

    fn run(&mut self, root: OpId, context: &Context) -> Result<(), PassError> {
        let function = context.get_op(root).as_op::<FuncOp>().unwrap();
        let region = function.body_region().id();
        for id in function.body_region().op_ids() {
            let op = context.get_op(id);
            let is_add = op.is::<DeferredAddOp>();
            if !is_add && !op.is::<DeferredXOrOp>() {
                continue;
            }
            let operands = op.operands();
            let old_result = op.results()[0];
            let ty = context.get_value(old_result).ty();
            let replacement: Box<dyn Operation> = if is_add {
                Box::new(ops::addi(context, operands[0], operands[1], ty).build())
            } else {
                Box::new(ops::xori(context, operands[0], operands[1], ty).build())
            };
            context.insert(tir::InsertionPoint::Region(region), replacement.id());
            replace_uses(
                context,
                old_result,
                context.get_op(replacement.id()).results()[0],
            );
            erase_op(context, id);
        }
        Ok(())
    }
}

fn fixture() -> (Context, ModuleOp) {
    let context = Context::with_default_dialects();
    context.register_dialect::<RewriteTestDialect>();
    let module = parse_in(
        &context,
        r#"module {
            func.func @early(%arg: !i8) -> !i8 {
                %x = freeze %arg : !i8
                %from_extra = test.keep_left %x, %x : !i8
                %from_builtin = xori %x, %x : !i8
                %result = addi %from_extra, %from_builtin : !i8
                -> %result
            }
            func.func @late(%arg: !i8) -> !i8 {
                %x = freeze %arg : !i8
                %zero = constant {value = 0} : !i8
                %from_exclusive = test.deferred_add %x, %zero : !i8
                %from_builtin = test.deferred_xor %x, %x : !i8
                %result = addi %from_exclusive, %from_builtin : !i8
                -> %result
            }
            module_end
        }"#,
    );
    (context, module)
}

fn function(context: &Context, module: &ModuleOp, name: &str) -> FuncOp {
    module_ops(context, module.id())
        .into_iter()
        .filter_map(|id| context.get_op(id).as_op::<FuncOp>())
        .find(|op| op.symbol_name() == name)
        .unwrap()
}

fn returned_value(context: &Context, op: &FuncOp) -> tir::ValueId {
    context.get_region(op.body_region().id()).results()[0]
}

#[test]
fn printing_after_eqsat_uses_the_live_return_operand() {
    let (context, module) = fixture();
    let early = function(&context, &module, stringify!(early));
    let mut pipeline = PassManager::new();
    pipeline.nest::<FuncOp>().add_pass(EqSatPass::new());
    pipeline.run(&context, module.id()).unwrap();

    let live_operand = returned_value(&context, &early);
    let mut printed = String::new();
    tir::print_ir(&early, &context, &mut tir::IRFormatter::new(&mut printed)).unwrap();
    let printed_operand = printed.lines().find_map(|line| {
        let mut fields = line.split_whitespace();
        if fields.next()? != stringify!(->) {
            return None;
        }
        fields.next()?.strip_prefix('%')?.parse::<u32>().ok()
    });
    assert_eq!(printed_operand, Some(live_operand.number()));
}

#[test]
fn lowering_exposes_only_the_checked_catalog_to_eqsat() {
    let (context, module) = fixture();
    let early = function(&context, &module, stringify!(early));
    let late = function(&context, &module, stringify!(late));
    let opaque = early
        .body_region()
        .op_ids()
        .into_iter()
        .find_map(|id| context.get_op(id).as_op::<KeepLeftOp>())
        .unwrap()
        .result();

    let mut baseline = PassManager::new();
    baseline.nest::<FuncOp>().add_pass(EqSatPass::new());
    baseline.run(&context, module.id()).unwrap();
    assert_eq!(returned_value(&context, &early), opaque);
    let producer = context
        .get_value(returned_value(&context, &late))
        .defining_op()
        .unwrap();
    assert!(context.get_op(producer).is::<ops::AddIOp>());

    let (context, module) = fixture();
    let late = function(&context, &module, stringify!(late));
    let defined = late
        .body_region()
        .op_ids()
        .into_iter()
        .find_map(|id| context.get_op(id).as_op::<ops::FreezeOp>())
        .unwrap()
        .result();
    let mut lowered = PassManager::new();
    lowered
        .nest::<FuncOp>()
        .add_pass(LowerTestArithmetic)
        .add_pass(EqSatPass::new());
    lowered.run(&context, module.id()).unwrap();
    assert_eq!(returned_value(&context, &late), defined);
    tir::check_types(&context).unwrap();
}

fn operand_fixture() -> (Context, ModuleOp) {
    let context = Context::with_default_dialects();
    let input = include_str!(concat!(stringify!(eqsat_operands), stringify!(.tir)));
    let module = parse_in(&context, input);
    (context, module)
}

#[test]
fn saturation_reads_edits_to_extracted_operations() {
    let (context, module) = operand_fixture();
    let factor = function(&context, &module, stringify!(factor));
    let args = factor.body_region().ports();
    let zero = factor
        .body_region()
        .op_ids()
        .into_iter()
        .find_map(|id| context.get_op(id).as_op::<ops::ConstantOp>())
        .unwrap()
        .result();
    let mut pass = EqSatPass::new();
    pass.run(factor.id(), &context).unwrap();
    let tables_after_first = {
        let db = context.database();
        db.schema()
            .tables()
            .filter(|(_, table)| db.table(table.name()).is_ok())
            .count()
    };

    let multiply = || {
        let value = returned_value(&context, &factor);
        let id = context.get_value(value).defining_op().unwrap();
        context.get_op(id).as_op::<ops::MulIOp>().unwrap()
    };
    let product = multiply();
    let sum = context
        .get_value(product.operands()[0])
        .defining_op()
        .unwrap();
    let addition = context.get_op(sum).as_op::<ops::AddIOp>().unwrap();
    assert_eq!(
        addition.operands().as_slice(),
        &[args[0].id(), args[1].id()]
    );
    assert_eq!(product.operands()[1], args[2].id());

    replace_uses(&context, args[1].id(), zero);
    pass.run(factor.id(), &context).unwrap();
    assert_eq!(
        multiply().operands().as_slice(),
        &[args[0].id(), args[2].id()]
    );
    tir::check_types(&context).unwrap();
    let db = context.database();
    assert_eq!(
        db.schema()
            .tables()
            .filter(|(_, table)| db.table(table.name()).is_ok())
            .count(),
        tables_after_first
    );
}

#[test]
fn nested_extraction_preserves_uses_outside_the_pass_scope() {
    let (context, module) = operand_fixture();
    let capture = function(&context, &module, stringify!(capture));
    let high = returned_value(&context, &capture);
    let low = capture
        .body_region()
        .op_ids()
        .into_iter()
        .find_map(|id| context.get_op(id).as_op::<ops::ConstantOp>())
        .unwrap()
        .result();
    let loop_op = capture
        .body_region()
        .op_ids()
        .into_iter()
        .find_map(|id| context.get_op(id).as_op::<tir::scf::ForOp>())
        .unwrap();
    let mut pass = EqSatPass::new();
    pass.run(loop_op.id(), &context).unwrap();
    let addition = loop_op
        .regions()
        .next()
        .unwrap()
        .op_ids()
        .into_iter()
        .find_map(|id| context.get_op(id).as_op::<ops::AddIOp>())
        .unwrap();
    replace_uses(&context, addition.operands()[1], low);
    pass.run(loop_op.id(), &context).unwrap();
    assert_eq!(returned_value(&context, &capture), high);
    assert!(context.has_value(high));
    tir::check_types(&context).unwrap();
}

fn assert_scoped_scalars(db: &mut tir_egglog::Database) {
    let table_count = db.table_count();
    assert_eq!(rules::scoped_value(db, 7).unwrap(), 8);
    assert_eq!(rules::scoped_value(db, 2).unwrap(), 4);
    assert_eq!(rules::scoped_value(db, 7).unwrap(), 8);
    assert_eq!(rules::scoped_pair(db, 7).unwrap(), (8, 2));
    assert_eq!(rules::scoped_projection(db, 7, true).unwrap(), 2);
    assert_eq!(rules::scoped_projection(db, 7, false).unwrap(), 4);
    assert_eq!(db.table_count(), table_count);
    let offset = rules::scoped_offset(db, 7).unwrap();
    assert!(offset.contains(db, 4, true).unwrap());
    assert!(!offset.contains(db, 4, false).unwrap());
    assert!(offset.contains(db, 7, false).unwrap());
    assert!(!offset.contains(db, 7, true).unwrap());
    assert!(!offset.contains(db, i64::MAX, false).unwrap());
}

#[test]
fn scoped_values_and_queries_use_their_captured_inputs() {
    use tir_egglog::Color;

    let mut engine = tir_egglog::EGraph::default();
    let db = engine.database_mut();
    rules::install_schema(db).unwrap();
    assert_scoped_scalars(db);

    rules::bind_eqsat_attr_int(db, |_, _| None).unwrap();
    for constructor in [
        rules::table_probe_term_original(db).unwrap(),
        rules::table_probe_term_input(db).unwrap(),
    ] {
        db.entry(constructor, &[]).unwrap();
    }
    let mut program = rules::Program::load(db).unwrap();
    let original = program.lookup_probe_term_original().unwrap().unwrap();
    let input = program.lookup_probe_term_input().unwrap().unwrap();
    program.insert_probe_seen((original,)).unwrap();
    program.insert_probe_alternate((input,)).unwrap();
    let color = program.color(&[Color::BASE]);

    let held = rules::scoped_query_in(db, color).unwrap();
    assert!(held.contains(db, original, true).unwrap());
    assert!(!held.contains(db, original, false).unwrap());
    assert!(!held.contains(db, input, true).unwrap());
    assert!(held.contains(db, input, false).unwrap());
    let mut program = rules::Program::load(db).unwrap();
    program.union_in(color, original, input).unwrap();

    let fresh = rules::scoped_query_in(db, color).unwrap();
    assert!(fresh.contains(db, input, true).unwrap());
    assert!(fresh.contains(db, original, false).unwrap());
    assert!(!held.contains(db, input, true).unwrap());
    assert!(!held.contains(db, original, false).unwrap());
    assert!(held.contains(db, original, true).unwrap());
    assert!(held.contains(db, input, false).unwrap());
    let (retained,) = held.rows(db).unwrap().next().unwrap().unwrap();
    assert!(matches!(retained, rules::ProbeTerm::Original));
}

#[test]
fn typechecking_observes_replaced_call_arguments_in_the_same_context() {
    let (context, module, _, body) = super::fixtures::parse_function(
        r#"module {
            %callee = func.declare @callee(!i32) -> !i32
            %caller = func.func @caller(%x: !i32, %wrong: !i64) -> !i32 {
                %result = func.call %callee(%x : !i32) -> !i32
                func.return %result
            }
            module_end
        }"#,
    );
    let region = context.get_region(body);
    let block = region.iter(context.clone()).next().expect("entry block");
    let call = block
        .op_ids()
        .into_iter()
        .find_map(|op| context.get_op(op).as_op::<tir::func::CallOp>())
        .expect("call");
    let args = block.arguments();
    let (valid, invalid) = (&args[0], &args[1]);
    let printed = || {
        let mut text = String::new();
        tir::print_ir(&module, &context, &mut tir::IRFormatter::new(&mut text)).unwrap();
        text
    };

    let before = printed();
    tir::check_types(&context).expect("original call matches");
    assert_eq!(printed(), before);

    replace_uses(&context, valid.id(), invalid.id());
    let invalid_ir = printed();
    let Err(tir::TypeCheckError::IllTyped { first, rest }) = tir::check_types(&context) else {
        panic!("the replacement changes the argument type");
    };
    assert!(std::iter::once(first).chain(rest).any(|diagnostic| {
        diagnostic.operation == call.id()
            && diagnostic.site == tir::ObligationSite::Operand(tir::OperandIndex(1))
            && diagnostic.detail() == "call argument"
            && diagnostic.expected == Some(valid.ty())
            && diagnostic.actual == Some(invalid.ty())
    }));
    assert_eq!(printed(), invalid_ir);

    replace_uses(&context, invalid.id(), valid.id());
    tir::check_types(&context).expect("repaired call matches again");
    assert_eq!(printed(), before);
}
