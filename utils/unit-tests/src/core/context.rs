//! Context tests: staged regions, port growth, interning and spine bumps.

use tir::{builtin, func::FuncOp, scf, BlockHandle, Commutative, Context, OpId, Operation, Use};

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
            r#"module {
%z1 = func.func @zeta() { func.return }
%z2 = func.func @zeta() { func.return }
%a1 = func.func @alpha() { func.return }
%a2 = func.func @alpha() { func.return }
module_end
}"#,
        );
        let table = tir::SymbolTable::build(&context, module.id());
        assert_eq!(table.names().collect::<Vec<_>>(), ["zeta", "alpha"]);
        assert!(table
            .verify(&context)
            .unwrap_err()
            .to_string()
            .contains("@zeta()"));
    }
}

#[test]
fn state_errors_follow_operand_walk_order() {
    for _ in 0..16 {
        let (context, module, _, body) = fixtures::parse_function(
            r#"module {
%f = func.func @main(%p: !ptr.p<!i32>, %v: !i32) {
  %s0 = state.entry_state : !state<memory>
  %s1 = state.entry_state : !state<memory>
  %s2 = ptr.store %v, %p state(%s0)
  %s3 = ptr.store %v, %p state(%s0)
  %s4 = ptr.store %v, %p state(%s1)
  %s5 = ptr.store %v, %p state(%s1)
  func.return
}
module_end
}"#,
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

    let attribute = first.named_attribute("size", tir::attributes::AttributeValue::UInt(4));
    assert_eq!(first.resolve(attribute.name), "size");
    assert_eq!(first.sym("size"), Some(attribute.name));

    // A name no one has used is not an id, so a lookup answers "absent"
    // instead of minting one.
    assert_eq!(first.sym("no_op_declares_this"), None);

    // Registered ops' attribute names are interned before any IR exists, so
    // they hold the low ids and a lookup never has to intern on a read path.
    let value = first
        .sym("value")
        .expect("builtin.constant declares 'value'");
    assert!(first.sym("sym_name").is_some());
    assert!(value.index() < tir::schema::OP_SCHEMAS.len());

    // Ids are per-context: a second context assigns them independently, and
    // the same spelling reaches the same attribute in each.
    let second = Context::with_default_dialects();
    let only_in_first = first.intern("a_name_only_the_first_context_sees");
    assert_eq!(
        first.resolve(only_in_first),
        "a_name_only_the_first_context_sees"
    );
    assert_eq!(second.sym("a_name_only_the_first_context_sees"), None);
    assert_eq!(first.sym("value"), second.sym("value"));
}

fn module_with_function(context: &Context) -> (OpId, OpId, BlockHandle) {
    let module = fixtures::parse_in(
        context,
        "module {\n%fn_demo = func.func @demo() -> !i32 {\n}\nmodule_end\n}",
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
    let add = builtin::ops::addi(&context, a.id(), b.id(), i32)
        .at(block.end())
        .build();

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
        r#"module {
            %caller = func.func @caller(%n: !i32) -> !i32 {
                %z = constant {value = 0} : !i32
                %s = constant {value = 1} : !i32
                %i, %r = scf.for %c = %z to %n step %s (%acc = %z) {
                    %v = func.call %callee(%acc : !i32) -> !i32
                    -> %v
                }
                -> %r
            }
            %callee = func.func @callee(%x: !i32) -> !i32 {
                -> %x
            }
            module_end
        }"#,
    );
    let ops = fixtures::module_ops(&context, module.id());
    let callee_val = context.get_op(ops[1]).results()[0];
    let caller_region = context.get_op(ops[0]).regions()[0];
    let loop_op = context
        .get_region(caller_region)
        .op_ids()
        .into_iter()
        .find(|&id| context.get_op(id).is::<scf::ForOp>())
        .expect("for op");
    let call_op = context
        .get_region(context.get_op(loop_op).regions()[0])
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
    let add = builtin::ops::addi(
        &context,
        lhs.id(),
        rhs.id(),
        builtin::IntegerType::new(&context, 32),
    )
    .build();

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
    let module = ModuleOpBuilder::new(&context).build();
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
    let c = builtin::ops::constant(&context, 1, i32_ty).build();
    context.builder().insert(body.end(), c.id());
    let add = builtin::ops::addi(&context, c.result(), c.result(), i32_ty).build();
    context.builder().insert(body.end(), add.id());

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
    // An attribute is its interned name plus an `AttributeValue`, whose widest
    // variant is `RegisterAttr::Assigned`.
    assert_eq!(std::mem::size_of::<tir::attributes::NamedAttribute>(), 32);
}

#[test]
fn insertion_points_place_and_move_operations_without_duplicate_membership() {
    use tir::InsertionPoint;

    let context = Context::with_default_dialects();
    let ty = builtin::IntegerType::new(&context, 32);
    let builder = context.builder();
    let view = context.view();
    let block = tir::BlockHandle::create(&context, vec![]);
    let graph_module =
        fixtures::parse_in(&context, "module {\nfunc.func @g() {\n->\n}\nmodule_end\n}");
    let graph = context.get_region(
        context
            .get_op(fixtures::module_ops(&context, graph_module.id())[0])
            .regions()[0],
    );
    let root = builtin::ops::constant(&context, 0, ty)
        .at(InsertionPoint::Root)
        .build();
    assert_eq!(view.insertion_point(root.id()), InsertionPoint::Root);

    let tail = builtin::ops::constant(&context, 1, ty)
        .at(block.end())
        .build();
    let head = builtin::ops::constant(&context, 2, ty)
        .at(InsertionPoint::Block {
            block: block.id(),
            position: 0,
        })
        .build();
    let middle = builtin::ops::constant(&context, 3, ty)
        .at(view.insertion_point(tail.id()))
        .build();
    assert_eq!(block.op_ids(), vec![head.id(), middle.id(), tail.id()]);

    builder.insert(block.end(), head.id());
    assert_eq!(block.op_ids(), vec![middle.id(), tail.id(), head.id()]);
    let node = builtin::ops::constant(&context, 4, ty)
        .at(InsertionPoint::Region(graph.id()))
        .build();
    builder.insert(InsertionPoint::Region(graph.id()), middle.id());
    assert_eq!(view.parent_nodes_region(node.id()), Some(graph.id()));
    assert_eq!(view.parent_nodes_region(middle.id()), Some(graph.id()));
    assert_eq!(block.op_ids(), vec![tail.id(), head.id()]);

    builder.insert(InsertionPoint::Root, tail.id());
    assert_eq!(block.op_ids(), vec![head.id()]);
    assert_eq!(view.insertion_point(tail.id()), InsertionPoint::Root);
}

#[test]
fn cfg_terminators_read_successors_without_legacy_blob_attributes() {
    let context = Context::with_default_dialects();
    let module = super::fixtures::parse_in(
        &context,
        r#"module {
            func.func @dispatch(%p: !i1, %x: !i32, %s: !i32) -> !i32 {
                cfg.cond_br %p, ^arm(%x : !i32), ^sw(%s : !i32)
              ^arm(%a: !i32):
                cfg.br ^done(%a : !i32)
              ^sw(%k: !i32):
                cfg.switch %k : !i32, [
                  default: ^done(%x : !i32),
                  10: ^done(%k : !i32)
                ]
              ^done(%r: !i32):
                func.return %r
            }
            module_end
        }"#,
    );

    let mut before = String::new();
    tir::print_ir(&module, &context, &mut tir::IRFormatter::new(&mut before)).unwrap();

    // Strip all successor-encoding attributes from cfg.br / cfg.cond_br / cfg.switch,
    // keeping only `cases` on cfg.switch. Successor + SuccessorArgument remain live.
    let cfg_ops: Vec<OpId> = super::fixtures::module_ops(&context, module.id())
        .into_iter()
        .flat_map(|op_id| context.get_op(op_id).regions())
        .flat_map(|region| context.get_region(region).block_ids())
        .flat_map(|block| context.get_block(block).op_ids())
        .filter(|&id| context.get_op(id).dialect().as_str() == "cfg")
        .collect();
    {
        let mut db = context.database_mut();
        let mut program = super::eqsat::replace_rules::Program::load_local(&mut db, &[]).unwrap();
        for id in cfg_ops {
            program
                .insert_strip_op((super::eqsat::replace_rules::OperationId::from_raw(
                    id.number(),
                ),))
                .unwrap();
        }
        program.strip_non_cases_attrs().unwrap();
        program.rebuild().unwrap();
    }

    let mut after = String::new();
    tir::print_ir(&module, &context, &mut tir::IRFormatter::new(&mut after)).unwrap();
    assert_eq!(after, before);
    tir::check_types(&context).unwrap();
}

#[test]
fn merge_modules_deduplicates_and_renames_types() {
    let context = Context::with_default_dialects();
    let into = fixtures::parse_in(
        &context,
        r#"module {
            type.def !Pair = !struct<{a: !i32, b: !i32}>
            type.def !B = !struct<{x: !i32}>
            type.def !A = !struct<{p: !ptr.p<!B>}>
            type.def !Node
            type.def !Leaf = !struct<{v: !i8}>
            %fn_f = func.func @f(%0: !ptr.p<!A>) -> !ptr.p<!A> {
                func.return %0
            }
            module_end
        }"#,
    );
    let from = fixtures::parse_in(
        &context,
        r#"module {
            type.def !Pair = !struct<{a: !i32, b: !i32}>
            type.def !B = !struct<{x: !i64}>
            type.def !A = !struct<{p: !ptr.p<!B>}>
            type.def !Node = !struct<{v: !i32}>
            type.def !Leaf
            %fn_g = func.func @g(%0: !ptr.p<!A>, %1: !ptr.p<!Pair>) -> !ptr.p<!A> {
                %2 = freeze %0 : !ptr.p<!A>
                func.return %2
            }
            %fn_h = func.func @h(%0: !ptr.p<!A>) -> !ptr.p<!A> {
                -> %0
            }
            module_end
        }"#,
    );

    tir::symbol_table::merge_modules(&context, into.id(), from.id()).unwrap();
    let mut rendered = String::new();
    tir::print_ir(&into, &context, &mut tir::IRFormatter::new(&mut rendered)).unwrap();

    assert!(
        rendered.contains("type.def !Pair = !struct<{a: !i32, b: !i32}>"),
        "{rendered}"
    );
    assert!(
        rendered.contains("type.def !B = !struct<{x: !i32}>"),
        "{rendered}"
    );
    assert!(
        rendered.contains("type.def !A = !struct<{p: !ptr.p<!B>}>"),
        "{rendered}"
    );
    assert!(
        rendered.contains("type.def !B.1 = !struct<{x: !i64}>"),
        "{rendered}"
    );
    assert!(
        rendered.contains("type.def !A.1 = !struct<{p: !ptr.p<!B.1>}>"),
        "{rendered}"
    );
    assert!(
        rendered.contains("type.def !Node = !struct<{v: !i32}>"),
        "{rendered}"
    );
    assert!(
        rendered.contains("type.def !Leaf = !struct<{v: !i8}>"),
        "{rendered}"
    );
    assert_eq!(rendered.matches("type.def ").count(), 7, "{rendered}");
    assert!(rendered.contains("func.func @f(%"), "{rendered}");
    assert!(
        rendered.contains(": !ptr.p<!A>) -> !ptr.p<!A>"),
        "{rendered}"
    );
    assert!(rendered.contains("func.func @g("), "{rendered}");
    assert!(rendered.contains(": !ptr.p<!A.1>, %"), "{rendered}");
    assert!(
        rendered.contains(": !ptr.p<!Pair>) -> !ptr.p<!A.1>"),
        "{rendered}"
    );
    assert!(rendered.contains("func.func @h("), "{rendered}");
    tir::check_types(&context).unwrap();
}
