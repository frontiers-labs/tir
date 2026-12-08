use std::any::{Any, TypeId};
use std::cmp::Ordering;

use crate::{
    BlockId, Context, Error,
    expr::{ExprId, ExprView, MetaEntry},
    ir_formatter::IRFormatter,
    parse::{Span, text::Parser as IRParser},
    region::RegionId,
    value::ValueId,
};

/// A declaration imported from Rust, identified by its owning Rust type.
pub trait NativeDeclaration: 'static {
    const NAME: &'static str;
    fn label() -> &'static str {
        Self::NAME
    }
}

/// An opaque identity for a registered Rust operation type. Its label is
/// diagnostic only; equality and hashing compare the Rust [`TypeId`].
#[derive(Clone, Copy)]
pub struct NativeIdentity {
    owner: TypeId,
    label: &'static str,
    schema: Option<&'static crate::OpSchema>,
}

impl std::fmt::Debug for NativeIdentity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NativeIdentity")
            .field("owner", &self.owner)
            .field("label", &self.label)
            .finish()
    }
}

impl PartialEq for NativeIdentity {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.owner == other.owner && self.label == other.label
    }
}

impl Eq for NativeIdentity {}

impl std::hash::Hash for NativeIdentity {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.owner.hash(state);
        self.label.hash(state);
    }
}

impl Ord for NativeIdentity {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.label, self.owner).cmp(&(other.label, other.owner))
    }
}

impl PartialOrd for NativeIdentity {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl NativeIdentity {
    pub fn of<T: NativeDeclaration>() -> Self {
        Self {
            owner: TypeId::of::<T>(),
            label: T::label(),
            schema: None,
        }
    }

    pub fn with_schema(mut self, schema: &'static crate::OpSchema) -> Self {
        self.schema = Some(schema);
        self
    }

    #[inline]
    pub(crate) fn schema(self) -> Option<&'static crate::OpSchema> {
        self.schema
    }

    pub fn as_str(self) -> &'static str {
        self.label
    }
}

struct RustOperation<T>(std::marker::PhantomData<T>);

impl<T: Operation> NativeDeclaration for RustOperation<T> {
    const NAME: &'static str = "";
    fn label() -> &'static str {
        T::name()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct OperationName(&'static str);

impl OperationName {
    pub fn of<T: Operation>() -> Self {
        Self(T::name())
    }

    pub fn as_str(self) -> &'static str {
        self.0
    }
}

impl std::fmt::Display for OperationName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::fmt::Debug for OperationName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("OperationName").field(&self.0).finish()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct DialectName(&'static str);

impl DialectName {
    pub fn of<T: crate::Dialect>() -> Self {
        Self(T::name())
    }

    pub fn of_operation<T: Operation>() -> Self {
        Self(T::dialect())
    }

    pub fn as_str(self) -> &'static str {
        self.0
    }
}

impl std::fmt::Display for DialectName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::fmt::Debug for DialectName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("DialectName").field(&self.0).finish()
    }
}

pub trait ImplementsOpInterface<I: ?Sized + 'static>: Operation {
    fn into_interface(self: Box<Self>) -> Box<I>;
}

id_newtype!(OpId);

/// Core trait for all operations in TIR.
pub trait Operation: 'static + Any {
    fn name() -> &'static str
    where
        Self: Sized;

    fn dialect() -> &'static str
    where
        Self: Sized;

    /// Static schema entry when declared via `define_op!`.
    fn op_schema() -> Option<&'static crate::OpSchema>
    where
        Self: Sized,
    {
        None
    }

    /// Unforgeable type-backed identity for this operation.
    fn native_identity() -> NativeIdentity
    where
        Self: Sized,
    {
        let id = NativeIdentity::of::<RustOperation<Self>>();
        match Self::op_schema() {
            Some(schema) => id.with_schema(schema),
            None => id,
        }
    }

    fn id(&self) -> OpId {
        self.handle().id
    }

    #[doc(hidden)]
    fn handle(&self) -> &OpHandle;

    fn from_op_instance(instance: OpHandle) -> Self
    where
        Self: Sized;

    fn from_op_instance_dyn(instance: OpHandle) -> Box<dyn Operation>
    where
        Self: Sized;

    fn into_any(self: Box<Self>) -> Box<dyn Any>;

    fn print<'a, 'b: 'a>(&'a self, fmt: &'a mut IRFormatter<'b>) -> Result<(), std::fmt::Error>;

    fn parse<'src>(
        parser: &mut IRParser<'src>,
        context: &Context,
    ) -> Result<Box<dyn Operation>, (Span, Error)>
    where
        Self: Sized;

    fn expr_operands(&self) -> ExprIds {
        self.handle().expr_operands()
    }

    fn operands(&self) -> ValueIds {
        self.handle().operands()
    }

    fn value_operands(&self) -> ValueIds {
        self.handle().value_operands()
    }

    fn state_operands(&self) -> ValueIds {
        self.handle().state_operands()
    }

    fn value_results(&self) -> ValueIds {
        self.handle().value_results()
    }

    fn state_results(&self) -> ValueIds {
        self.handle().state_results()
    }

    fn meta(&self) -> Vec<MetaEntry> {
        self.handle().meta()
    }

    fn meta_value(&self, name: &str) -> Option<ExprId> {
        self.handle().meta_value(name)
    }

    fn register_interfaces(_registry: &mut crate::Registry)
    where
        Self: Sized,
    {
    }

    fn parent_block(&self) -> Option<BlockId> {
        self.handle().parent_block()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InsertionPoint {
    Root,
    Region(crate::RegionId),
    Block {
        block: crate::BlockId,
        position: usize,
    },
    BlockEnd(crate::BlockId),
    Before(OpId),
    After(OpId),
}

/// An operation description handed to [`NewOp::insert`] to create a live op.
pub struct NewOp {
    pub(crate) declaration: NativeIdentity,
    pub(crate) operands: Vec<ExprId>,
    pub(crate) results: Vec<ValueId>,
    pub(crate) meta: Vec<MetaEntry>,
}

impl NewOp {
    pub fn insert(self, context: &Context, insertion: InsertionPoint) -> OpHandle {
        let id = context.builder().add_operation(insertion, self);
        OpHandle {
            context: context.clone(),
            id,
        }
    }

    pub fn new<T: Operation>(
        operands: Vec<ExprId>,
        results: Vec<ValueId>,
        meta: Vec<MetaEntry>,
    ) -> Self {
        Self {
            declaration: T::native_identity(),
            operands,
            results,
            meta,
        }
    }

    /// Construct a [`NewOp`] from an unforgeable [`NativeIdentity`] obtained via
    /// [`Operation::native_identity`].
    pub fn from_declaration(
        declaration: NativeIdentity,
        operands: Vec<ExprId>,
        results: Vec<ValueId>,
        meta: Vec<MetaEntry>,
    ) -> Self {
        Self {
            declaration,
            operands,
            results,
            meta,
        }
    }
}

/// Build a [`NewOp`] from an explicit declaration and
/// [`OpDesc`](crate::ir_schema::OpDesc), placing each named expression into its
/// positional operand slot (defaulting omitted slots to `Option(None)`).
pub fn new_op_from_named_desc(
    context: &Context,
    declaration: NativeIdentity,
    desc: &'static crate::ir_schema::OpDesc,
    named: &[(&str, ExprId)],
) -> NewOp {
    let none = context.expr(ExprView::Option(None));
    let mut operands = Vec::with_capacity(desc.operands.len());
    for port in desc.operands {
        if let Some((_, expr)) = named.iter().find(|(k, _)| *k == port.name) {
            operands.push(*expr);
        } else {
            operands.push(none);
        }
    }
    NewOp::from_declaration(declaration, operands, Vec::new(), Vec::new())
}

fn new_op_from_named_erased(
    context: &Context,
    declaration: NativeIdentity,
    dialect: &'static str,
    name: &'static str,
    named: &[(&str, ExprId)],
) -> NewOp {
    let schema = crate::registry::schema_for_kind(declaration)
        .unwrap_or_else(|| panic!("unregistered operation `{dialect}.{name}`"));
    new_op_from_named_desc(context, declaration, schema.desc, named)
}

/// Build a [`NewOp`] for `T` from named operand expressions, placing each
/// expression into its positional [`OpDesc::operands`](crate::ir_schema::OpDesc::operands)
/// slot (defaulting omitted slots to `Option(None)`).
pub fn new_op_from_named<T: Operation>(context: &Context, named: &[(&str, ExprId)]) -> NewOp {
    new_op_from_named_erased(
        context,
        T::native_identity(),
        T::dialect(),
        T::name(),
        named,
    )
}

pub type ExprIds = smallvec::SmallVec<[ExprId; 4]>;
pub type ValueIds = smallvec::SmallVec<[ValueId; 4]>;
pub type RegionIds = smallvec::SmallVec<[RegionId; 2]>;

/// Handle to a live operation stored in a [`Context`].
#[derive(Clone)]
pub struct OpHandle {
    pub context: Context,
    pub id: OpId,
}

impl std::fmt::Debug for OpHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("OpHandle").field(&self.id).finish()
    }
}

impl OpHandle {
    fn context(&self) -> Context {
        let context = self.context.clone();
        debug_assert!(
            context.view().has_operation(self.id),
            "handle to erased operation {:?}",
            self.id
        );
        context
    }

    /// All typed expression operands in positional slot order.
    pub fn expr_operands(&self) -> ExprIds {
        self.context().view().op_expr_operands(self.id)
    }

    /// The decoded [`ExprView`] of operand slot `index`.
    pub fn operand_view(&self, index: usize) -> Option<ExprView> {
        let ctx = self.context();
        let expr = *ctx.view().op_expr_operands(self.id).get(index)?;
        Some(ctx.view().expr(expr))
    }

    /// Look up this operation's registered schema, if any.
    pub fn schema(&self) -> Option<&'static crate::OpSchema> {
        crate::registry::schema_for_kind(self.kind())
    }

    /// Positional index of the named operand port in this operation's schema.
    pub fn port_index(&self, name: &str) -> Option<usize> {
        self.schema()?
            .desc
            .operands
            .iter()
            .position(|port| port.name == name)
    }

    /// The [`ExprId`] at the named operand port, or `None` if absent.
    pub fn port_expr(&self, name: &str) -> Option<ExprId> {
        let index = self.port_index(name)?;
        self.expr_operands().get(index).copied()
    }

    /// The decoded [`ExprView`] at the named operand port, or `None` if absent.
    pub fn port_view(&self, name: &str) -> Option<ExprView> {
        let expr = self.port_expr(name)?;
        Some(self.context().view().expr(expr))
    }

    /// Look up a named operand port first, then fall back to metadata of the same name.
    pub fn field_view(&self, name: &str) -> Option<ExprView> {
        self.port_view(name).or_else(|| self.meta_view(name))
    }

    /// All SSA values read across this operation's typed operands.
    pub fn operands(&self) -> ValueIds {
        self.context().view().op_operands(self.id)
    }

    pub fn results(&self) -> ValueIds {
        self.context().view().op_results(self.id)
    }

    pub fn value_operands(&self) -> ValueIds {
        self.context().view().values_among(&self.operands())
    }

    pub fn state_operands(&self) -> ValueIds {
        self.context().view().states_among(&self.operands())
    }

    pub fn value_results(&self) -> ValueIds {
        self.context().view().values_among(&self.results())
    }

    pub fn state_results(&self) -> ValueIds {
        self.context().view().states_among(&self.results())
    }

    /// All nested regions carried inside this operation's typed operands.
    pub fn regions(&self) -> RegionIds {
        self.context().view().op_regions(self.id)
    }

    pub fn meta(&self) -> Vec<MetaEntry> {
        self.context().view().op_meta(self.id)
    }

    pub fn meta_value(&self, name: &str) -> Option<ExprId> {
        self.context().view().op_meta_value(self.id, name)
    }

    pub fn meta_view(&self, name: &str) -> Option<ExprView> {
        let ctx = self.context();
        let id = ctx.view().op_meta_value(self.id, name)?;
        Some(ctx.view().expr(id))
    }

    /// Type-backed identity of this live operation.
    pub fn kind(&self) -> NativeIdentity {
        self.context()
            .view()
            .operation_kind(self.id)
            .expect("live operation")
    }

    /// Returns an opaque name for textual output, not operation identity.
    ///
    /// ```compile_fail
    /// fn is_function(op: &tir::OpHandle) -> bool {
    ///     op.name() == "func"
    /// }
    /// ```
    pub fn name(&self) -> OperationName {
        OperationName(self.identity().1)
    }

    pub fn dialect(&self) -> DialectName {
        DialectName(self.identity().0)
    }

    fn identity(&self) -> (&'static str, &'static str) {
        let kind = self.kind();
        let schema = crate::registry::schema_for_kind(kind)
            .unwrap_or_else(|| panic!("unregistered operation `{}`", kind.as_str()));
        schema.split_name()
    }

    pub fn parent_block(&self) -> Option<BlockId> {
        self.context().view().parent_block(self.id)
    }

    /// Returns whether this operation has Rust type `T`.
    pub fn is<T: Operation>(&self) -> bool {
        self.context().view().operation_kind(self.id) == Some(T::native_identity())
    }

    pub fn as_op<T: Operation + Sized>(self) -> Option<T> {
        if self.is::<T>() {
            Some(T::from_op_instance(self))
        } else {
            None
        }
    }

    pub fn as_dyn_op(self) -> Box<dyn Operation> {
        let kind = self.kind();
        let schema = crate::registry::schema_for_kind(kind)
            .unwrap_or_else(|| panic!("unregistered operation `{}`", kind.as_str()));
        (schema.construct)(self)
    }

    pub fn as_interface<I: ?Sized + 'static>(self) -> Option<Box<I>> {
        let context = self.context();
        let kind = self.kind();
        let converter = context.registry().find_op_interface::<I>(kind)?;
        Some(converter(self))
    }

    pub fn has_interface<I: ?Sized + 'static>(&self) -> bool {
        let context = self.context();
        context
            .view()
            .operation_kind(self.id)
            .is_some_and(|kind| context.registry().find_op_interface::<I>(kind).is_some())
    }
}

impl Default for OpId {
    fn default() -> Self {
        Self(u32::MAX)
    }
}

impl OpId {
    pub const ARGUMENT: OpId = OpId(u32::MAX);
}

/// Print an operation in generic attribute-free TIR syntax:
/// `%r0 = dialect.op(operand0, operand1) : !ty0 @{meta_k = meta_v}`.
pub fn print_generic_op(op: &OpHandle, fmt: &mut IRFormatter<'_>) -> Result<(), std::fmt::Error> {
    let ctx = &op.context;
    let Some((kind, results, operands, meta)) = ctx.view().op_print_parts(op.id) else {
        return Ok(());
    };
    if !results.is_empty() {
        for (i, &r) in results.iter().enumerate() {
            if i > 0 {
                fmt.write(", ")?;
            }
            write!(fmt, "%{}", r.number())?;
        }
        fmt.write(" = ")?;
    }
    let desc_name = crate::registry::schema_for_kind(kind)
        .map(|s| s.desc.name)
        .unwrap_or("<unknown.op>");
    fmt.write(desc_name)?;
    if !operands.is_empty() {
        let restore_params = if kind == crate::builtin::TypeDefOp::native_identity() {
            let names: Vec<String> = crate::builtin::TypeDefOp::from_op_instance(op.clone())
                .params()
                .into_iter()
                .map(|(name, _)| name)
                .collect();
            if !names.is_empty() {
                fmt.set_type_params(names);
                true
            } else {
                false
            }
        } else {
            false
        };
        fmt.write("(")?;
        for (i, &expr) in operands.iter().enumerate() {
            if i > 0 {
                fmt.write(", ")?;
            }
            ctx.view().with_expr(expr, |v| v.print(ctx, fmt))?;
        }
        fmt.write(")")?;
        if restore_params {
            fmt.set_type_params(Vec::new());
        }
    }
    if !results.is_empty() {
        fmt.write(" : ")?;
        if results.len() > 1 {
            fmt.write("(")?;
        }
        for (i, &r) in results.iter().enumerate() {
            if i > 0 {
                fmt.write(", ")?;
            }
            let ty = ctx.view().get_value(r).ty();
            ctx.registry().print_type(ty, fmt)?;
        }
        if results.len() > 1 {
            fmt.write(")")?;
        }
    }
    let origin_sym = ctx.sym("origin");
    let mut wrote_meta = false;
    for entry in &meta {
        if origin_sym == Some(entry.name) {
            continue;
        }
        if !wrote_meta {
            fmt.write(" @{")?;
            wrote_meta = true;
        } else {
            fmt.write(", ")?;
        }
        fmt.write(ctx.resolve(entry.name))?;
        fmt.write(" = ")?;
        if !fmt.write_expr_alias(entry.value)? {
            ctx.view().with_expr(entry.value, |v| v.print(ctx, fmt))?;
        }
    }
    if wrote_meta {
        fmt.write("}")?;
    }
    fmt.writeln("")?;
    Ok(())
}

/// Generic builder for any operation declared in Graphlog (`OpDesc`).
pub struct OpBuilder<T: Operation> {
    context: Context,
    operands: Vec<ExprId>,
    result_types: Vec<crate::TypeId>,
    meta: Vec<MetaEntry>,
    _marker: std::marker::PhantomData<T>,
}

impl<T: Operation> OpBuilder<T> {
    pub fn new(context: &Context) -> Self {
        Self {
            context: context.clone(),
            operands: Vec::new(),
            result_types: Vec::new(),
            meta: Vec::new(),
            _marker: std::marker::PhantomData,
        }
    }

    pub fn operand(mut self, expr: ExprId) -> Self {
        self.operands.push(expr);
        self
    }

    pub fn operands(mut self, exprs: impl IntoIterator<Item = ExprId>) -> Self {
        self.operands.extend(exprs);
        self
    }

    pub fn val(self, v: ValueId) -> Self {
        let e = self.context.expr(ExprView::Val(v));
        self.operand(e)
    }

    pub fn int(self, n: i64) -> Self {
        let e = self.context.expr(ExprView::Int(n));
        self.operand(e)
    }

    pub fn bits(self, b: tir_adt::APInt) -> Self {
        let e = self.context.expr(ExprView::Bits(b));
        self.operand(e)
    }

    pub fn bool(self, b: bool) -> Self {
        let e = self.context.expr(ExprView::Bool(b));
        self.operand(e)
    }

    pub fn str(self, s: &str) -> Self {
        let sym = self.context.intern(s);
        let e = self.context.expr(ExprView::String(sym));
        self.operand(e)
    }

    pub fn ty(self, ty: crate::TypeId) -> Self {
        let e = self.context.expr(ExprView::Type(ty));
        self.operand(e)
    }

    pub fn block(self, block: BlockId) -> Self {
        let e = self.context.expr(ExprView::Block(block));
        self.operand(e)
    }

    pub fn region(self, region: RegionId) -> Self {
        let e = self.context.expr(ExprView::Region(region));
        self.operand(e)
    }

    pub fn option(self, opt: Option<ExprId>) -> Self {
        let e = self.context.expr(ExprView::Option(opt));
        self.operand(e)
    }

    pub fn list(self, items: impl IntoIterator<Item = ExprId>) -> Self {
        let e = self
            .context
            .expr(ExprView::List(items.into_iter().collect()));
        self.operand(e)
    }

    pub fn term(self, name: &str, args: impl IntoIterator<Item = ExprId>) -> Self {
        let sym = self.context.intern(name);
        let e = self.context.expr(ExprView::Term {
            name: sym,
            args: args.into_iter().collect(),
        });
        self.operand(e)
    }

    pub fn result_type(mut self, ty: crate::TypeId) -> Self {
        self.result_types.push(ty);
        self
    }

    pub fn result_types(mut self, tys: impl IntoIterator<Item = crate::TypeId>) -> Self {
        self.result_types.extend(tys);
        self
    }

    pub fn meta(mut self, name: &str, value: ExprId) -> Self {
        let entry = self.context.meta(name, value);
        self.meta.push(entry);
        self
    }

    pub fn build(self, insertion: InsertionPoint) -> T {
        let results: Vec<ValueId> = self
            .result_types
            .into_iter()
            .map(|ty| self.context.builder().create_value(ty, None).id())
            .collect();
        let handle =
            NewOp::new::<T>(self.operands, results, self.meta).insert(&self.context, insertion);
        T::from_op_instance(handle)
    }
}

/// Defines a typed Rust operation wrapper, builder alias, constructor function,
/// and `OP_SCHEMAS` registration from a `const OpDesc` emitted by `Emit<Rust>`.
#[macro_export]
macro_rules! define_op {
    (
        $struct_name:ident,
        $builder_name:ident,
        $fn_name:ident,
        $desc_const:ident,
        $dialect:literal,
        $op:literal,
        true
    ) => {
        $crate::define_op!(
            @machine
            $struct_name,
            $builder_name,
            $fn_name,
            $desc_const,
            $dialect,
            $op,
            true
        );
    };
    (
        $struct_name:ident,
        $builder_name:ident,
        $fn_name:ident,
        $desc_const:ident,
        $dialect:literal,
        $op:literal,
        false
    ) => {
        $crate::define_op!(
            @machine
            $struct_name,
            $builder_name,
            $fn_name,
            $desc_const,
            $dialect,
            $op,
            false
        );
    };
    (
        $struct_name:ident,
        $builder_name:ident,
        $fn_name:ident,
        $desc_const:ident,
        $dialect:literal,
        $op:literal,
        $_full:literal
    ) => {
        $crate::define_op!(
            @inner
            $struct_name,
            $builder_name,
            $fn_name,
            $desc_const,
            $dialect,
            $op,
            None,
            None,
            None
        );
    };
    (
        @machine
        $struct_name:ident,
        $builder_name:ident,
        $fn_name:ident,
        $desc_const:ident,
        $dialect:literal,
        $op:literal,
        $is_terminator:ident
    ) => {
        impl $crate::ImplementsOpInterface<dyn $crate::backend::MachineInstruction> for $struct_name {
            fn into_interface(self: Box<Self>) -> Box<dyn $crate::backend::MachineInstruction> {
                self
            }
        }
        impl $crate::ImplementsOpInterface<dyn $crate::ResourceEffects> for $struct_name {
            fn into_interface(self: Box<Self>) -> Box<dyn $crate::ResourceEffects> {
                self
            }
        }
        $crate::define_op!(@machine_term $struct_name, $is_terminator);
        $crate::define_op!(
            @inner
            $struct_name,
            $builder_name,
            $fn_name,
            $desc_const,
            $dialect,
            $op,
            Some($crate::registry::convert_interface::<$struct_name, dyn $crate::backend::MachineInstruction>),
            Some($crate::registry::convert_interface::<$struct_name, dyn $crate::ResourceEffects>),
            $crate::define_op!(@machine_term_fn $struct_name, $is_terminator)
        );
    };
    (@machine_term $struct_name:ident, true) => {
        impl $crate::ImplementsOpInterface<dyn $crate::Terminator> for $struct_name {
            fn into_interface(self: Box<Self>) -> Box<dyn $crate::Terminator> {
                self
            }
        }
    };
    (@machine_term $struct_name:ident, false) => {};
    (@machine_term_fn $struct_name:ident, true) => {
        Some($crate::registry::convert_interface::<$struct_name, dyn $crate::Terminator>)
    };
    (@machine_term_fn $struct_name:ident, false) => {
        None
    };
    (
        @inner
        $struct_name:ident,
        $builder_name:ident,
        $fn_name:ident,
        $desc_const:ident,
        $dialect:expr,
        $op:expr,
        $mi_fn:expr,
        $re_fn:expr,
        $term_fn:expr
    ) => {
        #[derive(Clone, Debug)]
        pub struct $struct_name(pub $crate::OpHandle);

        pub type $builder_name = $crate::operation::OpBuilder<$struct_name>;

        #[allow(dead_code)]
        pub fn $fn_name(context: &$crate::Context) -> $builder_name {
            $builder_name::new(context)
        }

        impl $struct_name {
            #[allow(dead_code)]
            pub const DESC: &'static $crate::ir_schema::OpDesc = &$desc_const;

            #[doc(hidden)]
            pub const SCHEMA: $crate::OpSchema = $crate::OpSchema {
                declaration: <$struct_name as $crate::Operation>::native_identity,
                desc: &$desc_const,
                construct: <$struct_name as $crate::Operation>::from_op_instance_dyn,
                machine_instruction: $mi_fn,
                resource_effects: $re_fn,
                terminator: $term_fn,
            };

            #[allow(dead_code)]
            pub fn builder(context: &$crate::Context) -> $builder_name {
                $builder_name::new(context)
            }

            #[allow(dead_code)]
            pub fn result(&self) -> $crate::ValueId {
                self.0.results()[0]
            }

            #[allow(dead_code)]
            pub fn operand_expr(&self, index: usize) -> $crate::ExprId {
                self.0.expr_operands()[index]
            }
        }

        impl $struct_name {
            pub fn native_identity() -> $crate::NativeIdentity {
                <Self as $crate::Operation>::native_identity()
            }
        }

        impl $crate::Operation for $struct_name {
            fn name() -> &'static str {
                $op
            }
            fn dialect() -> &'static str {
                $dialect
            }
            fn op_schema() -> Option<&'static $crate::OpSchema> {
                Some(&Self::SCHEMA)
            }
            fn handle(&self) -> &$crate::OpHandle {
                &self.0
            }
            fn from_op_instance(instance: $crate::OpHandle) -> Self {
                Self(instance)
            }
            fn from_op_instance_dyn(instance: $crate::OpHandle) -> Box<dyn $crate::Operation> {
                Box::new(Self(instance))
            }
            fn into_any(self: Box<Self>) -> Box<dyn std::any::Any> {
                self
            }
            fn print<'a, 'b: 'a>(
                &'a self,
                fmt: &'a mut $crate::IRFormatter<'b>,
            ) -> Result<(), std::fmt::Error> {
                $crate::operation::print_generic_op(&self.0, fmt)
            }
            fn parse<'src>(
                parser: &mut $crate::parse::text::Parser<'src>,
                context: &$crate::Context,
            ) -> Result<Box<dyn $crate::Operation>, ($crate::parse::Span, $crate::Error)> {
                $crate::parse::ir::parse_generic_op_erased(
                    parser,
                    context,
                    <Self as $crate::Operation>::native_identity(),
                    <Self as $crate::Operation>::from_op_instance_dyn,
                )
            }
        }

        const _: () = {
            #[$crate::linkme::distributed_slice($crate::OP_SCHEMAS)]
            #[linkme(crate = $crate::linkme)]
            static SCHEMA: $crate::OpSchema = <$struct_name>::SCHEMA;
        };
    };
}

/// Implement `ImplementsOpInterface<dyn $iface>` for `$op` and register it globally.
#[macro_export]
macro_rules! register_op_interface {
    ($op:ty, $($iface:path),+ $(,)?) => {
        $(
            impl $crate::ImplementsOpInterface<dyn $iface> for $op {
                fn into_interface(self: Box<Self>) -> Box<dyn $iface> {
                    self
                }
            }
            const _: () = {
                static CONVERTER: fn($crate::OpHandle) -> Box<dyn $iface> =
                    $crate::registry::convert_interface::<$op, dyn $iface>;
                #[$crate::linkme::distributed_slice($crate::registry::OP_INTERFACE_REGISTRATIONS)]
                #[linkme(crate = $crate::linkme)]
                static REG: $crate::registry::OpInterfaceRegistration =
                    $crate::registry::OpInterfaceRegistration {
                        declaration: <$op as $crate::Operation>::native_identity,
                        interface_id: ::std::any::TypeId::of::<dyn $iface>,
                        converter: &CONVERTER,
                    };
            };
        )+
    };
}
