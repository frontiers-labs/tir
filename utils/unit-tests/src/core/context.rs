//! Context tests: staged regions, port growth, interning and spine bumps.

use tir::{builtin, func::FuncOp, BlockHandle, Commutative, Context, OpId, Operation, Use};

use super::fixtures;

#[test]
fn classifies_types_interned_after_earlier_queries() {
    let context = Context::new();
    let memory = builtin::StateType::memory(&context);
    assert_eq!(
        builtin::StateType::view(memory).map(|s| s.resource()),
        Some(builtin::StateResource::Memory)
    );

    let shared = context.clone();
    let integer = builtin::IntegerType::new(&shared, 32);
    assert_eq!(builtin::StateType::view(integer), None);
    assert_eq!(
        builtin::StateType::view(memory).map(|s| s.resource()),
        Some(builtin::StateResource::Memory)
    );
}

#[test]
fn symbol_errors_follow_definition_order() {
    for _ in 0..16 {
        let (context, module) = fixtures::parse(
            r#"builtin.module({
%z1 = func.func("zeta", !unit, { func.return(none, []) }) : !fn<() -> !unit>
%z2 = func.func("zeta", !unit, { func.return(none, []) }) : !fn<() -> !unit>
%a1 = func.func("alpha", !unit, { func.return(none, []) }) : !fn<() -> !unit>
%a2 = func.func("alpha", !unit, { func.return(none, []) }) : !fn<() -> !unit>
builtin.module_end
})"#,
        );
        let table = tir::SymbolTable::build(&context, module.id());
        assert_eq!(table.names().collect::<Vec<_>>(), ["zeta", "alpha"]);
        assert!(table
            .verify(&context)
            .unwrap_err()
            .to_string()
            .contains("zeta"));
    }
}

#[test]
fn state_errors_follow_operand_walk_order() {
    for _ in 0..16 {
        let (context, module, _, body) = fixtures::parse_function(
            r#"builtin.module({
%f = func.func("main", !unit, {
^bb0(%p: !ptr.p<!i32>, %v: !i32):
  %s0 = state.entry_state : !state<memory>
  %s1 = state.entry_state : !state<memory>
  %s2 = ptr.store(%v, %p, false, %s0) : !state<memory>
  %s3 = ptr.store(%v, %p, false, %s0) : !state<memory>
  %s4 = ptr.store(%v, %p, false, %s1) : !state<memory>
  %s5 = ptr.store(%v, %p, false, %s1) : !state<memory>
  func.return(none, [])
}) : !fn<(!ptr.p<!i32>, !i32) -> !unit>
builtin.module_end
})"#,
        );
        let first = context
            .get_op(context.get_region(body).op_ids()[0])
            .results()[0];
        let error = tir::verify_state_forks(&context, module.id())
            .unwrap_err()
            .to_string();
        assert!(
            error.contains(&format!(
                "state %{} has incompatible concurrent uses",
                first.number()
            )),
            "{error}"
        );
    }
}

#[test]
fn a_name_is_an_id_once_something_uses_it() {
    let first = Context::with_default_dialects();

    let size = first.intern("size");
    assert_eq!(first.resolve(size), "size");
    assert_eq!(first.sym("size"), Some(size));

    // A name no one has used is not an id, so a lookup answers "absent"
    // instead of minting one.
    assert_eq!(first.sym("no_op_declares_this"), None);

    // Ids are per-context: a second context assigns them independently.
    let second = Context::with_default_dialects();
    let only_in_first = first.intern("a_name_only_the_first_context_sees");
    assert_eq!(
        first.resolve(only_in_first),
        "a_name_only_the_first_context_sees"
    );
    assert_eq!(second.sym("a_name_only_the_first_context_sees"), None);
}

fn module_with_function(context: &Context) -> (OpId, OpId, BlockHandle) {
    let module = fixtures::parse_in(
        context,
        r#"builtin.module({
%fn_demo = func.func("demo", !i32, {
}) : !fn<() -> !i32>
builtin.module_end
})"#,
    );
    let func = fixtures::module_ops(context, module.id())[0];
    let body = context
        .get_op(func)
        .as_op::<FuncOp>()
        .expect("a func")
        .body();
    (module.id(), func, body)
}

#[test]
fn parent_block_tracks_membership() {
    let context = Context::with_default_dialects();
    let i32 = builtin::IntegerType::new(&context, 32);
    let builder = context.builder();
    let a = builder.create_value(i32, None);
    let b = builder.create_value(i32, None);

    let block = tir::BlockHandle::create(&context, vec![]);
    let add = builtin::ops::addi(&context)
        .val(a.id())
        .val(b.id())
        .option(None)
        .option(None)
        .result_type(i32)
        .build(block.end());

    // Inserting into a block records the parent, reachable from just the op.
    assert_eq!(context.view().parent_block(add.id()), Some(block.id()));
    assert_eq!(context.get_op(add.id()).parent_block(), Some(block.id()));

    // Moving back to root clears it.
    builder.insert(tir::InsertionPoint::Root, add.id());
    assert_eq!(context.view().parent_block(add.id()), None);
}

#[test]
fn parent_region_tracks_membership() {
    let context = Context::with_default_dialects();
    let region = tir::RegionHandle::create(&context);
    let block = tir::BlockHandle::create(&context, vec![]);

    region.add_block(block.id());
    assert_eq!(context.view().parent_region(block.id()), Some(region.id()));
}

#[test]
fn forward_references_bind_across_nested_regions() {
    let context = Context::with_default_dialects();
    let module = fixtures::parse_in(
        &context,
        r#"builtin.module({
            %caller = func.func("caller", !i32, {
            ^bb0(%n: !i32):
                %r = func.call(%callee, %n) : !i32
                func.return(some(%r), [])
            }) : !fn<(!i32) -> !i32>
            %callee = func.func("callee", !i32, {
            ^bb0(%x: !i32):
                func.return(some(%x), [])
            }) : !fn<(!i32) -> !i32>
            builtin.module_end
        })"#,
    );
    let ops = fixtures::module_ops(&context, module.id());
    let callee_val = context.get_op(ops[1]).results()[0];
    let caller_region = context.get_op(ops[0]).regions()[0];
    let call_op = context
        .get_region(caller_region)
        .op_ids()
        .into_iter()
        .find(|&id| context.get_op(id).is::<tir::func::CallOp>())
        .expect("call op");
    assert_eq!(context.get_op(call_op).operands()[0], callee_val);
    tir::check_types(&context).expect("bound forward call verifies");
}

#[test]
fn custom_interface_for_existing_op() {
    let context = Context::with_default_dialects();

    let lhs = context
        .builder()
        .create_value(builtin::IntegerType::new(&context, 32), None);
    let rhs = context
        .builder()
        .create_value(builtin::IntegerType::new(&context, 32), None);
    let add = builtin::ops::addi(&context)
        .val(lhs.id())
        .val(rhs.id())
        .option(None)
        .option(None)
        .result_type(builtin::IntegerType::new(&context, 32))
        .build(tir::InsertionPoint::Root);

    assert!(context.get_op(add.id()).has_interface::<dyn Commutative>());
    let iface = context
        .get_op(add.id())
        .as_interface::<dyn Commutative>()
        .expect("interface should be available");
    assert!(iface.is_commutative());
}

#[test]
fn identifies_operations_by_type() {
    use tir::builtin::{BuiltinDialect, ModuleOp, ModuleOpBuilder};
    use tir::{DialectName, OperationName};

    let context = Context::new();
    let region = tir::RegionHandle::create(&context);
    let module = ModuleOpBuilder::new(&context)
        .region(region.id())
        .build(tir::InsertionPoint::Root);
    let instance = context.get_op(module.id());

    assert!(instance.is::<ModuleOp>());
    assert!(!instance.is::<tir::func::FuncOp>());
    assert_eq!(instance.name(), OperationName::of::<ModuleOp>());
    assert_eq!(instance.dialect(), DialectName::of::<BuiltinDialect>());
}

#[test]
fn uses_of_lists_each_operand_slot() {
    let context = Context::with_default_dialects();
    let (_, _, body) = module_with_function(&context);
    let i32_ty = builtin::IntegerType::new(&context, 32);
    let c = builtin::ops::constant(&context)
        .int(1)
        .result_type(i32_ty)
        .build(body.end());
    let add = builtin::ops::addi(&context)
        .val(c.result())
        .val(c.result())
        .option(None)
        .option(None)
        .result_type(i32_ty)
        .build(body.end());

    let view = context.view();
    assert_eq!(
        view.uses_of(c.result()),
        [Use::new(add.id(), 0), Use::new(add.id(), 1)]
    );
    assert_eq!(view.users_of(c.result()), [add.id(); 2]);
    assert_eq!(view.use_count(c.result()), 2);
    assert!(view.is_used(c.result()));
    assert!(!view.is_used(add.result()));
}

#[test]
fn stored_entities_keep_their_size_budget() {
    // Metadata entries and expression ids stay compact handles into the Graphlog table.
    assert_eq!(std::mem::size_of::<tir::MetaEntry>(), 8);
    assert_eq!(std::mem::size_of::<tir::ExprId>(), 4);
}

#[test]
fn insertion_points_place_and_move_operations_without_duplicate_membership() {
    use tir::InsertionPoint;

    let context = Context::with_default_dialects();
    let ty = builtin::IntegerType::new(&context, 32);
    let builder = context.builder();
    let view = context.view();
    let block = tir::BlockHandle::create(&context, vec![]);
    let graph_module = fixtures::parse_in(
        &context,
        r#"builtin.module({
%g = func.func("g", !unit, {
->
}) : !fn<() -> !unit>
builtin.module_end
})"#,
    );
    let graph = context.get_region(
        context
            .get_op(fixtures::module_ops(&context, graph_module.id())[0])
            .regions()[0],
    );
    let root = builtin::ops::constant(&context)
        .int(0)
        .result_type(ty)
        .build(InsertionPoint::Root);
    assert_eq!(view.insertion_point(root.id()), InsertionPoint::Root);

    let tail = builtin::ops::constant(&context)
        .int(1)
        .result_type(ty)
        .build(block.end());
    let head = builtin::ops::constant(&context)
        .int(2)
        .result_type(ty)
        .build(InsertionPoint::Block {
            block: block.id(),
            position: 0,
        });
    let middle = builtin::ops::constant(&context)
        .int(3)
        .result_type(ty)
        .build(view.insertion_point(tail.id()));
    assert_eq!(block.op_ids(), vec![head.id(), middle.id(), tail.id()]);

    builder.insert(block.end(), head.id());
    assert_eq!(block.op_ids(), vec![middle.id(), tail.id(), head.id()]);
    let node = builtin::ops::constant(&context)
        .int(4)
        .result_type(ty)
        .build(InsertionPoint::Region(graph.id()));
    builder.insert(InsertionPoint::Region(graph.id()), middle.id());
    assert_eq!(view.parent_nodes_region(node.id()), Some(graph.id()));
    assert_eq!(view.parent_nodes_region(middle.id()), Some(graph.id()));
    assert_eq!(block.op_ids(), vec![tail.id(), head.id()]);

    builder.insert(InsertionPoint::Root, tail.id());
    assert_eq!(block.op_ids(), vec![head.id()]);
    assert_eq!(view.insertion_point(tail.id()), InsertionPoint::Root);
}

#[test]
fn cfg_terminators_read_successors_from_typed_target_operands() {
    let context = Context::with_default_dialects();
    let i1_ty = builtin::IntegerType::new(&context, 1);
    let i32_ty = builtin::IntegerType::new(&context, 32);
    let builder = context.builder();
    let p = builder.create_value(i1_ty, None);
    let x = builder.create_value(i32_ty, None);
    let s = builder.create_value(i32_ty, None);
    let a = builder.create_value(i32_ty, None);
    let k = builder.create_value(i32_ty, None);
    let r = builder.create_value(i32_ty, None);

    let region = tir::RegionHandle::create(&context);
    let entry = tir::BlockHandle::create(&context, vec![p.clone(), x.clone(), s.clone()]);
    let arm = tir::BlockHandle::create(&context, vec![a.clone()]);
    let sw = tir::BlockHandle::create(&context, vec![k.clone()]);
    let done = tir::BlockHandle::create(&context, vec![r.clone()]);
    region.add_block(entry.id());
    region.add_block(arm.id());
    region.add_block(sw.id());
    region.add_block(done.id());

    tir::cfg::ops::cond_br(&context)
        .val(p.id())
        .operand(tir::cfg::target_expr(&context, arm.id(), &[x.id()]))
        .operand(tir::cfg::target_expr(&context, sw.id(), &[s.id()]))
        .build(entry.end());
    tir::cfg::ops::br(&context)
        .operand(tir::cfg::target_expr(&context, done.id(), &[a.id()]))
        .build(arm.end());
    let case_10 = context.expr(tir::ExprView::Int(10));
    tir::cfg::ops::switch(&context)
        .val(k.id())
        .operand(tir::cfg::target_expr(&context, done.id(), &[x.id()]))
        .list([case_10])
        .list([tir::cfg::target_expr(&context, done.id(), &[k.id()])])
        .build(sw.end());
    let ret_expr = context.expr(tir::ExprView::Val(r.id()));
    tir::func::ReturnOpBuilder::new(&context)
        .option(Some(ret_expr))
        .list([])
        .build(done.end());

    let mod_region = tir::RegionHandle::create(&context);
    let mod_block = tir::BlockHandle::create(&context, vec![]);
    mod_region.add_block(mod_block.id());
    let module = builtin::ModuleOpBuilder::new(&context)
        .region(mod_region.id())
        .build(tir::InsertionPoint::Root);
    tir::func::lambda(&context, "dispatch", i32_ty, &region).build(mod_block.end());
    builtin::ModuleEndOpBuilder::new(&context).build(mod_block.end());

    let mut rendered = String::new();
    tir::print_ir(&module, &context, &mut tir::IRFormatter::new(&mut rendered)).unwrap();
    assert!(rendered.contains("cfg.cond_br"), "{rendered}");
    assert!(rendered.contains("cfg.switch"), "{rendered}");
    tir::check_types(&context).unwrap();
}

#[test]
fn merge_modules_deduplicates_and_renames_types() {
    let context = Context::with_default_dialects();
    let into = fixtures::parse_in(
        &context,
        r#"builtin.module({
            type.def("Pair", none, none, some(!struct<{a: !i32, b: !i32}>))
            type.def("B", none, none, some(!struct<{x: !i32}>))
            type.def("A", none, none, some(!struct<{p: !ptr.p<!B>}>))
            type.def("Node", none, none, none)
            type.def("Leaf", none, none, some(!struct<{v: !i8}>))
            %fn_f = func.func("f", !ptr.p<!A>, {
            ^bb0(%0: !ptr.p<!A>):
                func.return(some(%0), [])
            }) : !fn<(!ptr.p<!A>) -> !ptr.p<!A>>
            builtin.module_end
        })"#,
    );
    let from = fixtures::parse_in(
        &context,
        r#"builtin.module({
            type.def("Pair", none, none, some(!struct<{a: !i32, b: !i32}>))
            type.def("B", none, none, some(!struct<{x: !i64}>))
            type.def("A", none, none, some(!struct<{p: !ptr.p<!B>}>))
            type.def("Node", none, none, some(!struct<{v: !i32}>))
            type.def("Leaf", none, none, none)
            %fn_g = func.func("g", !ptr.p<!A>, {
            ^bb0(%0: !ptr.p<!A>, %1: !ptr.p<!Pair>):
                %2 = builtin.freeze(%0) : !ptr.p<!A>
                func.return(some(%2), [])
            }) : !fn<(!ptr.p<!A>, !ptr.p<!Pair>) -> !ptr.p<!A>>
            %fn_h = func.func("h", !ptr.p<!A>, {
            ^bb0(%0: !ptr.p<!A>):
                func.return(some(%0), [])
            }) : !fn<(!ptr.p<!A>) -> !ptr.p<!A>>
            builtin.module_end
        })"#,
    );

    tir::symbol_table::merge_modules(&context, into.id(), from.id()).unwrap();
    let mut rendered = String::new();
    tir::print_ir(&into, &context, &mut tir::IRFormatter::new(&mut rendered)).unwrap();

    assert!(
        rendered.contains(r#"type.def("Pair", none, none, some(!struct<{a: !i32, b: !i32}>))"#),
        "{rendered}"
    );
    assert!(
        rendered.contains(r#"type.def("B", none, none, some(!struct<{x: !i32}>))"#),
        "{rendered}"
    );
    assert!(
        rendered.contains(r#"type.def("A", none, none, some(!struct<{p: !ptr.p<!B>}>))"#),
        "{rendered}"
    );
    assert!(
        rendered.contains(r#"type.def("B.1", none, none, some(!struct<{x: !i64}>))"#),
        "{rendered}"
    );
    assert!(
        rendered.contains(r#"type.def("A.1", none, none, some(!struct<{p: !ptr.p<!B.1>}>))"#),
        "{rendered}"
    );
    assert!(
        rendered.contains(r#"type.def("Node", none, none, some(!struct<{v: !i32}>))"#),
        "{rendered}"
    );
    assert!(
        rendered.contains(r#"type.def("Leaf", none, none, some(!struct<{v: !i8}>))"#),
        "{rendered}"
    );
    assert_eq!(rendered.matches("type.def(").count(), 7, "{rendered}");
    assert!(rendered.contains(r#"func.func("f","#), "{rendered}");
    assert!(
        rendered.contains("!fn<(!ptr.p<!A>) -> !ptr.p<!A>>"),
        "{rendered}"
    );
    assert!(rendered.contains(r#"func.func("g","#), "{rendered}");
    assert!(
        rendered.contains("!fn<(!ptr.p<!A.1>, !ptr.p<!Pair>) -> !ptr.p<!A.1>>"),
        "{rendered}"
    );
    assert!(rendered.contains(r#"func.func("h","#), "{rendered}");
    tir::check_types(&context).unwrap();
}
