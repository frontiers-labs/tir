//! Data layout, target environment and scoped-metadata resolution.

use tir::{
    builtin::{ops, FloatType, IntegerType, NamedType, UnitType},
    func::FuncOpBuilder,
    ptr::PtrType,
    BlockHandle, Context, DataLayout, Endianness, ExprId, ExprView, InsertionPoint, Operation,
    RegionHandle, TargetEnv, LAYOUT_SPEC, TARGET_ENV,
};

fn empty_module(context: &Context, meta: Option<(&str, ExprId)>) -> tir::builtin::ModuleOp {
    let region = RegionHandle::create(context);
    let block = BlockHandle::create(context, vec![]);
    region.add_block(block.id());
    let mut b = ops::module(context).region(region.id());
    if let Some((k, v)) = meta {
        b = b.meta(k, v);
    }
    let module = b.build(InsertionPoint::Root);
    ops::module_end(context).build(block.end());
    module
}

fn target_entry(context: &Context, key: &str, value: ExprId) -> ExprId {
    let k = context.expr(ExprView::String(context.intern(key)));
    context.expr(ExprView::Term {
        name: context.intern("target.entry"),
        args: Box::new([k, value]),
    })
}

fn target_env_expr(context: &Context, entries: &[(&str, ExprId)]) -> ExprId {
    let args: Box<[ExprId]> = entries
        .iter()
        .map(|&(k, v)| target_entry(context, k, v))
        .collect();
    context.expr(ExprView::Term {
        name: context.intern("target.env"),
        args,
    })
}

#[test]
fn aggregates_require_explicit_layout() {
    let context = Context::with_default_dialects();
    let i32_ty = IntegerType::new(&context, 32);
    let i8_ty = IntegerType::new(&context, 8);
    let declared = NamedType::new(&context, "Declared");
    let alias = NamedType::new(&context, "Alias");
    let undeclared = NamedType::new(&context, "Undeclared");
    let struct_ty = tir::builtin::AggregateType::get(
        &context,
        tir::builtin::AggregateKind::Struct,
        &[
            ("tag", tir::TypeArg::Type(i8_ty)),
            ("value", tir::TypeArg::Type(i32_ty)),
        ],
    )
    .expect("struct type");

    let spec = tir::layout::LayoutSpec::new()
        .with_type(i32_ty, 32, 32)
        .with_type(declared, 64, 32)
        .to_expr(&context);

    let region = RegionHandle::create(&context);
    let block = BlockHandle::create(&context, vec![]);
    region.add_block(block.id());
    let module = ops::module(&context)
        .region(region.id())
        .meta(LAYOUT_SPEC, spec)
        .build(InsertionPoint::Root);
    ops::type_def(&context, "Alias", Some(i32_ty)).build(block.end());
    ops::type_def(&context, "Declared", Some(struct_ty)).build(block.end());
    ops::type_def(&context, "Undeclared", Some(struct_ty)).build(block.end());
    ops::module_end(&context).build(block.end());

    let layout = DataLayout::for_op(&context, module.id()).expect("layout in scope");
    assert_eq!(layout.size_in_bits(alias), Some(32));
    assert_eq!(layout.size_in_bits(declared), Some(64));
    assert_eq!(layout.size_in_bits(undeclared), None);
}

#[test]
fn layout_accessors_read_the_declared_spec() {
    let context = Context::with_default_dialects();
    let little = context.expr(ExprView::String(context.intern("little")));
    let big = context.expr(ExprView::String(context.intern("big")));

    let spec = tir::layout::LayoutSpec::new()
        .with_option("endianness", little)
        .with_option("stack_align", context.expr(ExprView::Int(128)))
        .with_type(PtrType::opaque(&context), 32, 32)
        .with_type(IntegerType::new(&context, 1), 8, 8)
        .with_type(IntegerType::new(&context, 16), 16, 16)
        .with_type(FloatType::f64(&context), 64, 64)
        .to_expr(&context);
    let layout = DataLayout::from_expr(&context, spec).expect("layout");
    assert_eq!(layout.endianness(), Some(Endianness::Little));
    assert_eq!(layout.stack_alignment(), Some(128));
    assert_eq!(layout.pointer_size(), Some(32));
    assert_eq!(layout.size_in_bits(IntegerType::new(&context, 1)), Some(8));
    assert_eq!(
        layout.abi_alignment(IntegerType::new(&context, 16)),
        Some(16)
    );
    assert_eq!(
        layout.preferred_alignment(IntegerType::new(&context, 16)),
        Some(16)
    );
    assert_eq!(layout.abi_alignment(FloatType::f64(&context)), Some(64));
    assert_eq!(layout.abi_alignment(IntegerType::new(&context, 128)), None);

    let big_spec = tir::layout::LayoutSpec::new()
        .with_option("endianness", big)
        .with_option("custom_opt", context.expr(ExprView::Int(1)))
        .to_expr(&context);
    let big_layout = DataLayout::from_expr(&context, big_spec).expect("big layout");
    assert_eq!(big_layout.endianness(), Some(Endianness::Big));
    assert!(big_layout.get("custom_opt").is_some());
    assert!(big_layout.get("stack_align").is_none());
}

#[test]
fn ir_entries_override_the_target_default_key_by_key() {
    let context = Context::with_default_dialects();
    let little = context.expr(ExprView::String(context.intern("little")));
    let override_spec = tir::layout::LayoutSpec::new()
        .with_option("endianness", little)
        .with_type(PtrType::opaque(&context), 32, 32)
        .to_expr(&context);
    let module = empty_module(&context, Some((LAYOUT_SPEC, override_spec)));

    let types = [("i32", 32, 32), ("p", 64, 64)];
    let default = tir::data_layout_spec(&context, Endianness::Big, 128, &types);

    let layout = DataLayout::for_op_with_default(&context, module.id(), Some(default))
        .expect("target default applies");

    assert_eq!(layout.endianness(), Some(Endianness::Little));
    assert_eq!(layout.pointer_size(), Some(32));
    assert_eq!(
        layout.abi_alignment(IntegerType::new(&context, 32)),
        Some(32)
    );
    assert_eq!(layout.stack_alignment(), Some(128));
}

#[test]
fn the_target_default_applies_where_the_ir_declares_nothing() {
    let context = Context::with_default_dialects();
    let module = empty_module(&context, None);
    let default = tir::data_layout_spec(&context, Endianness::Little, 64, &[("p", 64, 64)]);

    let layout = DataLayout::for_op_with_default(&context, module.id(), Some(default))
        .expect("target default applies");

    assert_eq!(layout.pointer_size(), Some(64));
}

#[test]
fn a_target_default_needs_no_enclosing_scope() {
    let context = Context::with_default_dialects();
    let spec = tir::layout::LayoutSpec::new()
        .with_option("stack_align", context.expr(ExprView::Int(64)))
        .to_expr(&context);

    let layout = DataLayout::from_expr(&context, spec).expect("a layout spec");
    assert_eq!(layout.stack_alignment(), Some(64));
    let non_spec = context.expr(ExprView::Int(64));
    assert!(DataLayout::from_expr(&context, non_spec).is_none());
}

#[test]
fn target_env_accessors_read_the_declared_spec() {
    let context = Context::with_default_dialects();
    let arch = context.expr(ExprView::String(context.intern("riscv64")));
    let cpu = context.expr(ExprView::String(context.intern("sifive-u74")));
    let feat_m = context.expr(ExprView::String(context.intern("m")));
    let feat_c = context.expr(ExprView::String(context.intern("c")));
    let features = context.expr(ExprView::List(Box::new([feat_m, feat_c])));
    let smem = context.expr(ExprView::Int(65536));

    let env_expr = target_env_expr(
        &context,
        &[
            ("arch", arch),
            ("cpu", cpu),
            ("features", features),
            ("shared_memory", smem),
        ],
    );
    let module = empty_module(&context, Some((TARGET_ENV, env_expr)));
    let env = TargetEnv::for_op(&context, module.id()).expect("environment in scope");
    assert_eq!(env.arch().as_deref(), Some("riscv64"));
    assert_eq!(env.cpu().as_deref(), Some("sifive-u74"));
    assert!(env.has_feature("m"));
    assert!(env.has_feature("c"));
    assert!(!env.has_feature("v"));
    assert_eq!(env.get("shared_memory"), Some(smem));
}

#[test]
fn a_target_description_needs_no_enclosing_scope() {
    let context = Context::with_default_dialects();
    let spec = tir::target_env_spec(&context, "arm64", &[]);
    let env = TargetEnv::from_expr(&context, spec).expect("spec is a target.env");
    assert_eq!(env.arch().as_deref(), Some("arm64"));
    assert!(TargetEnv::from_expr(&context, context.expr(ExprView::Int(0))).is_none());
}

#[test]
fn nothing_is_in_scope_without_the_metadata() {
    let context = Context::with_default_dialects();
    let module = empty_module(&context, None);
    assert!(DataLayout::for_op(&context, module.id()).is_none());
    assert!(TargetEnv::for_op(&context, module.id()).is_none());
}

#[test]
fn a_nested_op_reads_and_overrides_enclosing_scopes() {
    let context = Context::with_default_dialects();
    let little = context.expr(ExprView::String(context.intern("little")));
    let i32_ty = IntegerType::new(&context, 32);
    let i64_ty = IntegerType::new(&context, 64);
    let outer_layout = tir::layout::LayoutSpec::new()
        .with_option("endianness", little)
        .with_type(i32_ty, 32, 32)
        .with_type(i64_ty, 64, 64)
        .to_expr(&context);
    let inner_layout = tir::layout::LayoutSpec::new()
        .with_type(i32_ty, 32, 8)
        .to_expr(&context);

    let outer_env = tir::target_env_spec(&context, "riscv64", &["m".into(), "a".into()]);
    let inner_env = tir::target_env_spec(&context, "riscv64", &["c".into()]);

    let region = RegionHandle::create(&context);
    let block = BlockHandle::create(&context, vec![]);
    region.add_block(block.id());
    let module = ops::module(&context)
        .region(region.id())
        .meta(LAYOUT_SPEC, outer_layout)
        .meta(TARGET_ENV, outer_env)
        .build(InsertionPoint::Root);

    let fn_region = RegionHandle::create(&context);
    let fn_block = BlockHandle::create(&context, vec![]);
    fn_region.add_block(fn_block.id());
    let unit = UnitType::new(&context);
    let func = FuncOpBuilder::new(&context)
        .str("f")
        .ty(unit)
        .region(fn_region.id())
        .result_type(tir::builtin::FnType::new(&context, &[], unit))
        .meta(LAYOUT_SPEC, inner_layout)
        .meta(TARGET_ENV, inner_env)
        .build(block.end());
    let end = ops::module_end(&context).build(block.end());

    // Sibling reads outer scope untouched.
    let outer_dl = DataLayout::for_op(&context, end.id()).expect("outer layout");
    assert_eq!(outer_dl.endianness(), Some(Endianness::Little));
    assert_eq!(outer_dl.abi_alignment(i32_ty), Some(32));

    // Inner func overrides i32 alignment while keeping i64 and endianness.
    let inner_dl = DataLayout::for_op(&context, func.id()).expect("inner layout");
    assert_eq!(inner_dl.endianness(), Some(Endianness::Little));
    assert_eq!(inner_dl.abi_alignment(i32_ty), Some(8));
    assert_eq!(inner_dl.abi_alignment(i64_ty), Some(64));

    // Inner target env replaces the features list.
    let resolved_env = TargetEnv::for_op(&context, func.id()).expect("inner env");
    assert!(resolved_env.has_feature("c"));
    assert!(!resolved_env.has_feature("m"));
    assert_eq!(module.body().op_ids().len(), 2);
}
