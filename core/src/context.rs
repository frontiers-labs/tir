pub(crate) mod attribute_store;
mod keys;
mod op_spec;
mod queries;
mod records;
mod revisions;

#[allow(dead_code)]
mod ir_program {
    include!(concat!(env!("OUT_DIR"), "/ir_program.rs"));
}
#[allow(dead_code)]
mod fixups {
    include!(concat!(env!("OUT_DIR"), "/fixups.rs"));
}
use crate::{
    Dialect, Error, OpId, Operation, OperationParser, TypeId,
    attributes::{AttributeValue, NamedAttribute},
    block::{BlockHandle, BlockId},
    builtin::BuiltinDialect,
    dialects::{
        cfg::CfgDialect, fp::FpDialect, func::FuncDialect, scf::ScfDialect, state::StateDialect,
    },
    ir_formatter::IRFormatter,
    operation::{ImplementsOpInterface, OpHandle, downcast_op_interface, op_interface_converter},
    parse::text::Parser as IRParser,
    ptr::PtrDialect,
    region::{RegionHandle, RegionId},
    ty::{Spellings, Terms, TypeArg, TypeParser, TypeSpelling},
    value::{Use, Value, ValueId},
    vector::VectorDialect,
};
use records::{BlockRow, Defines, OperationRow, Place, Placement, Record, RegionRow, ValueRow};
use std::rc::Rc;
use std::sync::atomic::AtomicU32;
use std::{
    any::Any,
    cell::{Cell, Ref, RefCell, RefMut},
    collections::HashMap,
    sync::{Arc, Mutex},
};
use tir_adt::Sym;
use tir_egglog::{Database, EGraph, RawValues, Read, Value as EggValue, Write};

/// A context owns the structural IR relations in its egglog engine.
#[derive(Clone)]
pub struct Context(std::rc::Rc<Inner>);
impl AsRef<Terms> for Context {
    fn as_ref(&self) -> &Terms {
        self.terms()
    }
}

pub struct ContextIterator<I: GetFromContext> {
    context: Context,
    elements: Vec<I>,
    current_front: usize,
}
pub trait GetFromContext {
    type Item;
    fn get_from_context(&self, context: &Context) -> Self::Item;
}
struct Registry {
    dialects: HashMap<&'static str, Arc<dyn Dialect>>,
    reg_classes: HashMap<(crate::ty::Name, crate::ty::Name), crate::backend::regalloc::RegClassId>,
    spellings: Spellings,
    terms: Rc<Terms>,
    core_types: bool,
    op_interfaces: Vec<op_spec::InterfaceRegistration>,
}
#[derive(Clone)]
pub struct Names(Rc<RefCell<Registry>>);
impl Names {
    /// The name `sym` was interned from.
    pub fn name(&self, sym: Sym) -> String {
        self.0.borrow().terms.symbol_text(sym)
    }

    pub fn name_at(&self, index: usize) -> Option<String> {
        self.0.borrow().terms.symbol_at(index)
    }

    pub fn intern(&self, name: &str) -> Sym {
        self.0.borrow().terms.intern_symbol(name)
    }

    /// `ty` as the IR spells it.
    pub fn type_spelling(&self, ty: TypeId) -> String {
        let registry = self.0.borrow();
        let mut out = String::new();
        registry
            .spellings
            .print(ty, &mut IRFormatter::new(&mut out))
            .expect("type print must succeed");
        out
    }
}

struct Inner {
    registry: Rc<RefCell<Registry>>,
    terms: Rc<Terms>,
    engine: Rc<RefCell<EGraph>>,
    next_id: Arc<AtomicU32>,
    saturation: Arc<Mutex<Option<Saturation>>>,
    origin: Cell<Option<crate::parse::Span>>,
    keys: keys::Keys,
    revisions: revisions::Revisions,
    constructing: Cell<Option<OpId>>,
}

#[derive(Clone, Copy)]
struct Saturation {
    invocation: i64,
    root: OpId,
}

pub(crate) struct SaturationScope<'a>(&'a Mutex<Option<Saturation>>);

impl Drop for SaturationScope<'_> {
    fn drop(&mut self) {
        *self.0.lock().unwrap() = None;
    }
}

impl Context {
    pub fn new() -> Self {
        let mut engine = EGraph::default();
        ir_program::bind_integer_width(engine.database_mut(), tir_symbolic::term::integer_width)
            .unwrap_or_else(|error| panic!("IR integer width: {error}"));
        ir_program::bind_bool_attribute(engine.database_mut(), attribute_store::boolean)
            .unwrap_or_else(|error| panic!("IR bool attribute: {error}"));
        ir_program::bind_case_attribute(engine.database_mut(), attribute_store::case_name)
            .unwrap_or_else(|error| panic!("IR case attribute: {error}"));
        ir_program::bind_int_attribute(engine.database_mut(), attribute_store::int_literal)
            .unwrap_or_else(|error| panic!("IR int attribute: {error}"));
        ir_program::bind_predicate_attribute(engine.database_mut(), attribute_store::predicate)
            .unwrap_or_else(|error| panic!("IR predicate attribute: {error}"));
        ir_program::bind_type_attribute(engine.database_mut(), attribute_store::type_value)
            .unwrap_or_else(|error| panic!("IR type attribute: {error}"));
        ir_program::bind_case_at(engine.database_mut(), attribute_store::case_at)
            .unwrap_or_else(|error| panic!("IR case_at: {error}"));
        ir_program::bind_int_to_string(engine.database_mut(), attribute_store::int_to_string)
            .unwrap_or_else(|error| panic!("IR int_to_string: {error}"));
        ir_program::bind_bit_attribute(engine.database_mut(), attribute_store::bit_value)
            .unwrap_or_else(|error| panic!("IR bit attribute: {error}"));
        ir_program::bind_int_attr_value(engine.database_mut(), attribute_store::int_attr_value)
            .unwrap_or_else(|error| panic!("IR int attr value: {error}"));
        ir_program::bind_fp_exceptions_observable(
            engine.database_mut(),
            attribute_store::fp_exceptions_observable,
        )
        .unwrap_or_else(|error| panic!("IR fp exceptions observable: {error}"));
        ir_program::bind_ctor_variadic_tail(
            engine.database_mut(),
            tir_symbolic::term::ctor_variadic_tail,
        )
        .expect("IR type constructor variadic tail");
        ir_program::bind_layout_index_option(
            engine.database_mut(),
            attribute_store::layout_index_option,
        )
        .expect("IR layout index option");
        ir_program::bind_layout_opaque_pointer_width(
            engine.database_mut(),
            attribute_store::layout_opaque_pointer_width,
        )
        .expect("IR layout pointer width");
        ir_program::bind_int_aligned(engine.database_mut(), attribute_store::int_aligned)
            .unwrap_or_else(|error| panic!("IR int aligned: {error}"));
        ir_program::bind_inc_last_segment(engine.database_mut(), attribute_store::inc_last_segment)
            .unwrap_or_else(|error| panic!("IR inc_last_segment: {error}"));
        ir_program::bind_segments_1(engine.database_mut(), attribute_store::segments_1)
            .unwrap_or_else(|error| panic!("IR segments_1: {error}"));
        ir_program::bind_segments_2(engine.database_mut(), attribute_store::segments_2)
            .unwrap_or_else(|error| panic!("IR segments_2: {error}"));
        ir_program::bind_segments_4(engine.database_mut(), attribute_store::segments_4)
            .unwrap_or_else(|error| panic!("IR segments_4: {error}"));
        crate::typecheck::bind(engine.database_mut()).expect("typechecking primitives");
        op_spec::bind_native(&mut engine);
        ir_program::install_schema(engine.database_mut()).expect(stringify!(IR schema));
        crate::passes::eqsat::generated::install_schema(engine.database_mut())
            .expect(stringify!(EqSat schema));
        let keys = keys::install(&mut engine).expect(stringify!(IR entity keys));
        let revisions = revisions::Revisions::new(engine.database());
        let next_id = Arc::new(AtomicU32::new(0));
        let saturation = Arc::new(Mutex::new(None::<Saturation>));
        let active_invocation = saturation.clone();
        let active_root = saturation.clone();
        let db = engine.database_mut();
        use crate::passes::eqsat::generated;
        generated::bind_ir_lowering_integer_attribute(db, attribute_store::integer).unwrap();
        generated::bind_ir_lowering_literal_attribute(db, attribute_store::literal).unwrap();
        generated::bind_values_invocation(db, move |_, _| {
            Some((*active_invocation.lock().ok()?)?.invocation)
        })
        .unwrap();
        generated::bind_values_invocation_root(db, move |_, _| {
            Some(generated::OperationId::from_raw(
                (*active_root.lock().ok()?)?.root.raw(),
            ))
        })
        .unwrap();
        let engine = Rc::new(RefCell::new(engine));
        let terms = Rc::new(Terms::with_engine(engine.clone(), next_id.clone()));
        for schema in crate::schema::OP_SCHEMAS {
            for attribute in schema.attributes {
                terms.intern_symbol(attribute.name);
            }
        }
        Self(std::rc::Rc::new(Inner {
            registry: Rc::new(RefCell::new(Registry {
                dialects: HashMap::new(),
                reg_classes: HashMap::new(),
                spellings: Spellings::new(terms.clone()),
                terms: terms.clone(),
                core_types: false,
                op_interfaces: Vec::new(),
            })),
            engine,
            next_id,
            saturation,
            terms,
            origin: Cell::new(None),
            keys,
            revisions,
            constructing: Cell::new(None),
        }))
    }

    /// Inspect the relations that own the live IR.
    pub fn database(&self) -> Ref<'_, Database> {
        Ref::map(self.0.engine.borrow(), EGraph::database)
    }

    /// Borrow the live IR relations mutably to run a compiled CDSL program.
    pub fn database_mut(&self) -> RefMut<'_, Database> {
        RefMut::map(self.0.engine.borrow_mut(), EGraph::database_mut)
    }

    /// Convert an unshared context into a standalone engine for Egglog experiments.
    /// Returns `None` if another handle still shares the engine.
    pub fn into_egraph(self) -> Option<EGraph> {
        let Inner {
            registry,
            terms,
            engine,
            ..
        } = Rc::into_inner(self.0)?;
        drop(registry);
        drop(terms);
        Rc::into_inner(engine).map(RefCell::into_inner)
    }

    pub(crate) fn egraph(&self) -> RefMut<'_, EGraph> {
        self.engine()
    }

    #[cfg(feature = "interp")]
    pub(crate) fn eqsat_database_with_tables(
        &self,
        tables: &[&tir_egglog::LocalTable],
    ) -> Result<(tir_egglog::Database, Vec<tir_egglog::LocalTable>), tir_egglog::Error> {
        self.egraph().database().clone_with_local_tables(tables)
    }

    fn engine(&self) -> RefMut<'_, EGraph> {
        self.0.engine.borrow_mut()
    }

    /// A revision that advances whenever facts affecting `root`'s subtree change.
    pub fn subtree_revision(&self, root: OpId) -> u64 {
        self.0.revisions.subtree(self, root)
    }

    pub(crate) fn ir_revision(&self) -> (tir_egglog::DatabaseId, u64) {
        self.0.revisions.all(self.0.engine.borrow().database())
    }

    pub(crate) fn begin_eqsat(&self, root: OpId) -> SaturationScope<'_> {
        *self.0.saturation.lock().unwrap() = Some(Saturation {
            invocation: i64::from(self.mint()),
            root,
        });
        SaturationScope(&self.0.saturation)
    }

    fn mint(&self) -> u32 {
        self.0
            .next_id
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    }

    fn fresh_op(&self) -> OpId {
        let sort = self.0.keys.op_sort;
        OpId::new(self.engine().database_mut().fresh(sort).raw())
    }

    fn fresh_value(&self) -> ValueId {
        let sort = self.0.keys.value_sort;
        ValueId::from_number(self.engine().database_mut().fresh(sort).raw())
    }

    fn fresh_region(&self) -> RegionId {
        let sort = self.0.keys.region_sort;
        RegionId::new(self.engine().database_mut().fresh(sort).raw())
    }

    fn fresh_block(&self) -> BlockId {
        let sort = self.0.keys.block_sort;
        BlockId::new(self.engine().database_mut().fresh(sort).raw())
    }

    fn eq_val(&self, raw: u32) -> EggValue {
        self.database().find(EggValue::new(raw))
    }

    fn eq_raw(&self, value: EggValue) -> u32 {
        self.database().find(value).raw()
    }

    pub fn intern(&self, name: &str) -> Sym {
        self.terms().intern_symbol(name)
    }
    pub fn with_default_dialects() -> Self {
        let context = Context::new();

        context.register_dialect::<BuiltinDialect>();
        context.register_dialect::<crate::builtin::TypeDialect>();
        context.register_dialect::<crate::layout::LayoutDialect>();
        context.register_dialect::<CfgDialect>();
        context.register_dialect::<FpDialect>();
        context.register_dialect::<FuncDialect>();
        context.register_dialect::<PtrDialect>();
        context.register_dialect::<ScfDialect>();
        context.register_dialect::<StateDialect>();
        context.register_dialect::<VectorDialect>();
        context.declare_core_types();

        context
    }

    fn declare_core_types(&self) {
        let terms = self.terms();
        for (name, default) in [
            ("struct", TypeArg::Nat(0)),
            ("variant", TypeArg::Type(terms.int(32))),
        ] {
            let Some(ctor) = terms.ctor_named("type", name) else {
                continue;
            };
            terms
                .set_default(ctor, default)
                .expect("each core constructor has one default");
        }
        self.registry_mut().core_types = true;
    }

    pub(crate) fn core_type_names(&self) -> Option<&'static [&'static str]> {
        self.registry()
            .core_types
            .then_some(&["struct", "variant", "union", "array"])
    }

    fn registry(&self) -> Ref<'_, Registry> {
        self.0.registry.borrow()
    }

    fn registry_mut(&self) -> RefMut<'_, Registry> {
        self.0.registry.borrow_mut()
    }

    pub fn terms(&self) -> &Terms {
        &self.0.terms
    }

    pub fn names(&self) -> Names {
        Names(self.0.registry.clone())
    }

    pub fn sym(&self, name: &str) -> Option<Sym> {
        self.terms().symbol_lookup(name)
    }

    pub fn resolve(&self, sym: Sym) -> String {
        self.terms().symbol_text(sym)
    }

    pub fn named_attribute(&self, name: &str, value: AttributeValue) -> NamedAttribute {
        NamedAttribute::new(self.intern(name), value)
    }

    pub fn register_dialect<D: Dialect>(&self) {
        let mut dialect = D::new();
        Arc::<dyn Dialect>::get_mut(&mut dialect)
            .unwrap()
            .register_operations(self);
        Arc::<dyn Dialect>::get_mut(&mut dialect)
            .unwrap()
            .register_types(self);
        self.registry_mut().dialects.insert(D::name(), dialect);
    }

    pub fn register_reg_classes(&self, classes: &'static [crate::backend::regalloc::RegClassInfo]) {
        self.register_type("backend", &crate::backend::RegClassType::spelling(self));
        for class in classes {
            self.note_reg_class(crate::backend::regalloc::RegClassId::new(class));
        }
    }

    pub(crate) fn note_reg_class(&self, class: crate::backend::regalloc::RegClassId) {
        let terms = self.terms();
        let key = (terms.name(class.dialect()), terms.name(class.name()));
        let known = self.registry().reg_classes.contains_key(&key);
        if !known {
            self.registry_mut().reg_classes.insert(key, class);
        }
    }

    pub fn resolve_reg_class(&self, name: &str) -> Option<crate::backend::regalloc::RegClassId> {
        let registry = self.registry();
        let named = registry
            .reg_classes
            .values()
            .filter(|class| class.name() == name);
        named.min_by_key(|class| class.dialect()).copied()
    }

    pub(crate) fn reg_class(
        &self,
        target: crate::ty::Name,
        class: crate::ty::Name,
    ) -> Option<crate::backend::regalloc::RegClassId> {
        self.registry().reg_classes.get(&(target, class)).copied()
    }

    pub fn find_dialect<D: Dialect>(&self) -> Option<Arc<D>> {
        self.registry()
            .dialects
            .get(D::name())
            .cloned()
            .and_then(|d| {
                let d: Arc<dyn Any + Send + Sync> = d;
                d.downcast::<D>().ok()
            })
    }

    pub fn register_operation_interface<Op, I>(&self)
    where
        Op: ImplementsOpInterface<I>,
        I: ?Sized + 'static,
    {
        self.register_operation::<Op>();
        self.install_op_interface::<I>(Op::native_identity(), op_interface_converter::<Op, I>);
    }

    pub(crate) fn get_dyn_op(&self, op: OpHandle) -> Box<dyn Operation> {
        let kind = self.operation_kind(op.id).expect("live operation");
        self.operation_factory(kind)
            .expect("registered operation constructor")(op)
    }

    pub(crate) fn get_op_interface<I: ?Sized + 'static>(&self, op: OpHandle) -> Option<Box<I>> {
        let converter = self.find_op_interface::<I>(&self.operation_kind(op.id)?)?;
        let erased = converter(op);
        downcast_op_interface::<I>(erased)
    }

    pub fn get_parser(&self, dialect: &str, name: &str) -> Result<OperationParser, Error> {
        let registry = self.registry();
        let dialect = registry
            .dialects
            .get(dialect)
            .ok_or(Error::UnknownDialect(dialect.to_string()))?;
        dialect.get_parser(name)
    }

    pub fn register_type(&self, dialect: &'static str, spelling: &TypeSpelling) {
        self.registry_mut().spellings.register(dialect, spelling);
    }

    pub fn register_type_parser(
        &self,
        dialect: &'static str,
        key: &'static str,
        parser: TypeParser,
    ) {
        self.registry_mut()
            .spellings
            .register_parser(dialect, key, parser);
    }

    pub fn get_type_parser(&self, dialect: &str, name: &str) -> Result<TypeParser, Error> {
        let registry = self.registry();
        if let Some(parser) = registry.spellings.parser(dialect, name) {
            return Ok(parser);
        }
        if registry.dialects.contains_key(dialect) {
            Err(Error::UnknownType(dialect.to_string(), name.to_string()))
        } else {
            Err(Error::UnknownDialect(dialect.to_string()))
        }
    }

    pub fn parse_type_mnemonic(&self, dialect: &str, name: &str) -> Result<TypeId, Error> {
        let parser = self.get_type_parser(dialect, name)?;
        let mut p = IRParser::new("");
        parser(name, &mut p, self).map_err(|(_, err)| err)
    }

    pub fn types_where(&self, keep: impl Fn(TypeId) -> bool) -> Vec<TypeId> {
        (0..self.terms().len())
            .map(TypeId::from_number)
            .filter(|&ty| keep(ty))
            .collect()
    }

    pub fn state_resource(&self, ty: TypeId) -> Option<crate::builtin::StateResource> {
        crate::builtin::StateType::view(ty).map(|state| state.resource())
    }

    pub fn is_state_type(&self, ty: TypeId) -> bool {
        self.state_resource(ty).is_some()
    }

    pub fn is_variadic_tail(&self, ty: TypeId) -> bool {
        self.registry().spellings.is_variadic_tail(ty)
    }

    pub fn type_to_string(&self, ty: TypeId) -> String {
        let mut out = String::new();
        {
            let mut fmt = IRFormatter::new(&mut out);
            self.print_type(ty, &mut fmt)
                .expect("type print must succeed");
        }
        out
    }

    pub fn type_arg_to_string(&self, arg: &crate::TypeArg, names: &[String]) -> String {
        let mut out = String::new();
        {
            let mut fmt = IRFormatter::new(&mut out);
            fmt.set_type_params(names.to_vec());
            self.registry()
                .spellings
                .print_arg(arg, &mut fmt)
                .expect("type print must succeed");
        }
        out
    }

    pub fn print_type(&self, ty: TypeId, fmt: &mut IRFormatter<'_>) -> Result<(), std::fmt::Error> {
        self.registry().spellings.print(ty, fmt)
    }

    pub fn get_op(&self, id: OpId) -> OpHandle {
        assert!(self.has_operation(id), "live operation {id:?}");
        OpHandle {
            context: self.clone(),
            id,
        }
    }

    pub fn get_block(&self, id: BlockId) -> BlockHandle {
        assert!(self.has_block(id), "live block {id:?}");
        BlockHandle {
            context: self.clone(),
            id,
        }
    }

    pub fn get_region(&self, id: RegionId) -> RegionHandle {
        assert!(self.has_region(id), "live region {id:?}");
        RegionHandle {
            context: self.clone(),
            id,
        }
    }

    pub fn values_among(&self, ids: &[ValueId]) -> crate::operation::ValueIds {
        self.filter_states(ids, false)
    }

    pub fn states_among(&self, ids: &[ValueId]) -> crate::operation::ValueIds {
        self.filter_states(ids, true)
    }

    pub fn users_of(&self, value: ValueId) -> Vec<OpId> {
        self.uses_of(value)
            .into_iter()
            .map(|r#use| r#use.op)
            .collect()
    }

    pub fn use_count(&self, value: ValueId) -> usize {
        self.uses_of(value).len()
    }

    pub fn is_block_argument(&self, id: ValueId) -> bool {
        self.block_of_argument(id).is_some()
    }

    pub fn is_region_port(&self, id: ValueId) -> bool {
        self.region_of_port(id).is_some()
    }

    fn filter_states(&self, ids: &[ValueId], states: bool) -> crate::operation::ValueIds {
        ids.iter()
            .copied()
            .filter(|id| {
                self.has_value(*id) && self.is_state_type(self.get_value(*id).ty()) == states
            })
            .collect()
    }
    fn lookup(&self, table: &str, keys: impl tir_egglog::IntoValues) -> Option<EggValue> {
        self.engine()
            .read(|state| state.lookup(table, keys))
            .unwrap_or_else(|error| panic!("{table}: {error}"))
    }

    fn put(&self, table: &str, keys: Vec<EggValue>, value: EggValue) {
        let mut engine = self.engine();
        engine
            .update(|mut state| state.remove(table, RawValues(keys.clone())))
            .unwrap_or_else(|error| panic!("{table}: {error}"));
        engine
            .update(|mut state| state.set(table, RawValues(keys), value))
            .unwrap_or_else(|error| panic!("{table}: {error}"));
    }

    fn delete(&self, table: &str, keys: Vec<EggValue>) {
        self.engine()
            .update(|mut state| state.remove(table, RawValues(keys)))
            .unwrap_or_else(|error| panic!("{table}: {error}"));
    }

    fn boolean(&self, flag: bool) -> EggValue {
        self.engine().base_to_value(flag)
    }
    fn int(&self, n: impl Into<i64>) -> EggValue {
        self.engine().base_to_value(n.into())
    }
    fn text(&self, text: impl Into<String>) -> EggValue {
        self.engine().base_to_value(text.into())
    }
    fn integer(&self, value: EggValue) -> i64 {
        self.engine().value_to_base(value)
    }
    fn string(&self, value: EggValue) -> String {
        self.engine().value_to_base(value)
    }

    fn erase_row(&self, name: &str, row: &[EggValue]) {
        let mut engine = self.engine();
        let db = engine.database_mut();
        let table = db.table(name).expect("IR table");
        let arity = db.schema().table(table).key_arity();
        db.remove(table, &row[..arity]);
    }

    fn erase_by(&self, name: &str, columns: &[usize], key: &[EggValue]) {
        for row in self.indexed(name, columns, key, &[]) {
            self.erase_row(name, &row);
        }
    }

    fn indexed(
        &self,
        name: &str,
        key_columns: &[usize],
        keys: &[EggValue],
        order: &[usize],
    ) -> Vec<Vec<EggValue>> {
        let mut engine = self.engine();
        let db = engine.database_mut();
        let table = db
            .table(name)
            .unwrap_or_else(|error| panic!("{name}: {error}"));
        let index = db.add_kept_index(table, key_columns, order);
        db.listed(index, keys)
            .map(|row| row.values().collect())
            .collect()
    }

    pub fn has_operation(&self, id: OpId) -> bool {
        self.record::<OperationRow>(id.raw()).is_some()
    }
    pub fn has_value(&self, id: ValueId) -> bool {
        self.value_record(id).is_some()
    }
    pub fn has_region(&self, id: RegionId) -> bool {
        self.record::<RegionRow>(id.raw()).is_some()
    }
    pub fn has_block(&self, id: BlockId) -> bool {
        self.record::<BlockRow>(id.raw()).is_some()
    }

    pub fn get_value(&self, id: ValueId) -> Value {
        let row = self.value_record(id).expect("live value");
        let defining = match row.def {
            Defines::Result(op) => Some(op),
            _ => None,
        };
        Value::new(id, TypeId::from_number(row.ty as u32), defining)
    }
    pub fn region_of_port(&self, id: ValueId) -> Option<RegionId> {
        match self.value_record(id)?.def {
            Defines::RegionPort(region) => Some(region),
            _ => None,
        }
    }
    pub fn block_of_argument(&self, id: ValueId) -> Option<BlockId> {
        match self.value_record(id)?.def {
            Defines::BlockArgument(block) => Some(block),
            _ => None,
        }
    }
    pub fn parent_block(&self, op: OpId) -> Option<BlockId> {
        match self.record::<OperationRow>(op.raw())?.place {
            Place::Block(block) => Some(block),
            _ => None,
        }
    }
    pub fn parent_nodes_region(&self, op: OpId) -> Option<RegionId> {
        match self.record::<OperationRow>(op.raw())?.place {
            Place::Graph(region) => Some(region),
            _ => None,
        }
    }
    pub fn region_of_op(&self, op: OpId) -> Option<RegionId> {
        match self.record::<OperationRow>(op.raw())?.place {
            Place::Graph(region) => Some(region),
            Place::Block(block) => self.parent_region(block),
            Place::Root => None,
        }
    }
    pub fn parent_op(&self, op: OpId) -> Option<OpId> {
        self.region_parent_op(self.region_of_op(op)?)
    }
    pub fn parent_region(&self, b: BlockId) -> Option<RegionId> {
        self.record::<BlockRow>(b.raw())?.region
    }
    pub(crate) fn region_parent_op(&self, r: RegionId) -> Option<OpId> {
        self.record::<RegionRow>(r.raw())?.owner
    }
    pub(crate) fn region_entry(&self, region: RegionId) -> Option<BlockId> {
        self.record::<RegionRow>(region.raw())?.entry
    }
    pub(crate) fn region_is_nodes(&self, r: RegionId) -> bool {
        self.record::<RegionRow>(r.raw())
            .is_some_and(|row| row.mode == "graph")
    }
    pub(crate) fn op_operands(&self, op: OpId) -> crate::operation::ValueIds {
        self.indexed("Operand", &[0], &[self.eq_val(op.raw())], &[1])
            .into_iter()
            .map(|row| self.read_operand(row[2]))
            .collect()
    }
    fn read_operand(&self, class: EggValue) -> ValueId {
        self.0
            .keys
            .operand
            .decode(&self.database(), class)
            .expect(stringify!(live operand))
    }
    fn intern_operand_class(&self, value: ValueId) -> EggValue {
        let support = match self.value_record(value).map(|r| r.def) {
            Some(Defines::Result(owner)) => self
                .record::<OperationRow>(owner.raw())
                .and_then(|row| row.support),
            _ => None,
        };
        let mut engine = self.engine();
        let db = engine.database_mut();
        self.0
            .keys
            .operand
            .encode(db, value, support)
            .expect(stringify!(operand class))
    }
    pub(crate) fn op_results(&self, op: OpId) -> crate::operation::ValueIds {
        self.definitions(Defines::Result(op)).collect()
    }
    fn definitions(&self, definition: Defines) -> impl Iterator<Item = ValueId> {
        let def_val = {
            let mut engine = self.engine();
            definition.encode(engine.database_mut(), &self.0.keys)
        };
        let rows = self.indexed("Value", &[0], &[def_val], &[1]);
        let engine = self.0.engine.borrow();
        let db = engine.database();
        let keys = &self.0.keys;
        rows.into_iter()
            .filter_map(|r| {
                keys.decode_value_spec(db, r[2])
                    .map(|(id, _, _)| ValueId::from_number(id))
            })
            .collect::<Vec<_>>()
            .into_iter()
    }
    pub(crate) fn op_regions(&self, op: OpId) -> crate::operation::RegionIds {
        let owner_val = {
            let mut engine = self.engine();
            self.0.keys.encode_opt_op(engine.database_mut(), Some(op))
        };
        self.indexed("Region", &[2], &[owner_val], &[3])
            .into_iter()
            .map(|r| RegionId::new(self.eq_raw(r[0])))
            .collect()
    }
    pub(crate) fn op_successors(&self, op: OpId) -> Vec<(BlockId, Vec<usize>)> {
        let op_key = self.eq_val(op.raw());
        self.indexed(stringify!(Successor), &[0], &[op_key], &[1])
            .into_iter()
            .map(|row| {
                let edge = row[1];
                let dest = BlockId::new(self.eq_raw(row[2]));
                let slots = self
                    .indexed(
                        stringify!(SuccessorArgument),
                        &[0, 1],
                        &[op_key, edge],
                        &[2],
                    )
                    .into_iter()
                    .map(|arg| self.integer(arg[3]) as usize)
                    .collect();
                (dest, slots)
            })
            .collect()
    }
    pub(crate) fn block_arguments(&self, block: BlockId) -> Vec<Value> {
        self.definitions(Defines::BlockArgument(block))
            .map(|v| self.declared_value(v))
            .collect()
    }
    fn declared_value(&self, id: ValueId) -> Value {
        let ty = self.value_record(id).expect("parameter").declared;
        Value::new(id, TypeId::from_number(ty as u32), None)
    }
    pub(crate) fn region_ports(&self, region: RegionId) -> Vec<Value> {
        self.definitions(Defines::RegionPort(region))
            .map(|v| self.declared_value(v))
            .collect()
    }
    pub(crate) fn region_results(&self, region: RegionId) -> Vec<ValueId> {
        self.indexed("Yield", &[0], &[self.eq_val(region.raw())], &[1])
            .into_iter()
            .map(|row| self.read_operand(row[2]))
            .collect()
    }
    pub(crate) fn block_ops(&self, block: BlockId) -> Vec<OpId> {
        self.members(Place::Block(block), 3)
    }
    fn member_tail(&self, place: Place) -> (usize, Option<i64>) {
        let mut engine = self.engine();
        let db = engine.database_mut();
        let place_val = place.encode(db, &self.0.keys);
        let table = db.table("Operation").expect("operation table");
        let index = db.add_kept_index(table, &[2], &[3, 4]);
        let key = [place_val];
        let count = db.listed_len(index, &key);
        if count == 0 {
            return (0, None);
        }
        let last = db.listed_nth(index, &key, count - 1).expect("last member");
        (count, Some(db.base_value(last[3])))
    }
    fn members(&self, place: Place, order: usize) -> Vec<OpId> {
        let place_val = {
            let mut engine = self.engine();
            place.encode(engine.database_mut(), &self.0.keys)
        };
        self.indexed("Operation", &[2], &[place_val], &[order])
            .into_iter()
            .map(|r| OpId::new(self.eq_raw(r[0])))
            .collect()
    }
    pub(crate) fn region_ops(&self, region: RegionId) -> Vec<OpId> {
        self.members(Place::Graph(region), 4)
    }
    pub(crate) fn region_blocks(&self, region: RegionId) -> Vec<BlockId> {
        let reg_val = {
            let mut engine = self.engine();
            self.0
                .keys
                .encode_opt_region(engine.database_mut(), Some(region))
        };
        self.indexed("Block", &[1], &[reg_val], &[2])
            .into_iter()
            .map(|r| BlockId::new(self.eq_raw(r[0])))
            .collect()
    }
    pub(crate) fn subtree_ops(&self, roots: &[OpId]) -> Vec<OpId> {
        let scoped = queries::reader_at(self);
        roots
            .iter()
            .filter(|&&root| self.has_operation(root))
            .flat_map(|&root| {
                let mut ops = vec![root];
                for region in self.op_regions(root) {
                    let mut engine = self.engine();
                    let db = engine.database_mut();
                    let table = scoped.id(db).expect(stringify!(live reader table));
                    let index = db.add_kept_index(table, &[1], &[]);
                    let key = [db.find(EggValue::new(region.raw()))];
                    ops.extend(
                        db.listed(index, &key)
                            .map(|r| OpId::new(db.find(r[0]).raw())),
                    );
                }
                ops
            })
            .collect()
    }
    fn operand_classes(&self, value: ValueId) -> Vec<EggValue> {
        self.0.keys.operand.classes(&self.database(), value)
    }
    pub fn uses_of(&self, value: ValueId) -> Vec<Use> {
        self.operand_classes(value)
            .into_iter()
            .flat_map(|class| self.indexed(stringify!(Operand), &[2], &[class], &[]))
            .map(|r| Use::new(OpId::new(self.eq_raw(r[0])), self.integer(r[1]) as usize))
            .collect()
    }
    pub fn is_used(&self, value: ValueId) -> bool {
        !self.uses_of(value).is_empty()
    }
    pub fn result_uses(&self, value: ValueId) -> Vec<(RegionId, usize)> {
        self.operand_classes(value)
            .into_iter()
            .flat_map(|class| self.indexed(stringify!(Yield), &[2], &[class], &[]))
            .map(|row| {
                (
                    RegionId::new(self.eq_raw(row[0])),
                    self.integer(row[1]) as usize,
                )
            })
            .collect()
    }

    pub(crate) fn sibling_reads(&self, root: RegionId) -> Vec<(OpId, OpId)> {
        let scoped = queries::depends_on(self);
        let mut engine = self.engine();
        let db = engine.database_mut();
        let table = scoped.id(db).expect(stringify!(live dependency table));
        let index = db.add_kept_index(table, &[0], &[]);
        let key = [db.find(EggValue::new(root.raw()))];
        db.listed(index, &key)
            .map(|r| {
                (
                    OpId::new(db.find(r[1]).raw()),
                    OpId::new(db.find(r[2]).raw()),
                )
            })
            .collect()
    }
    fn normalize_binding(&self, region: RegionId, binding: &crate::Binding) {
        for (role, pairs) in [
            ("entry", binding.ports.clone().zip(binding.operands.clone())),
            ("exit", binding.results.clone().zip(binding.exit.clone())),
            (
                "feedback",
                binding.ports.clone().zip(binding.continue_.clone()),
            ),
        ] {
            for (from, to) in pairs {
                self.put(
                    "Binding",
                    vec![
                        self.eq_val(region.raw()),
                        self.text(role),
                        self.int(from as i64),
                    ],
                    self.int(to as i64),
                );
            }
        }
    }
    fn normalize_op(&self, id: OpId) {
        if self.0.constructing.get() == Some(id) {
            return;
        }
        let key = self.eq_val(id.raw());
        let op = self.get_op(id);
        let branch_edges = op
            .clone()
            .as_interface::<dyn crate::BranchTerminator>()
            .map(|branch| branch.successor_operand_slots());
        for name in ["Successor", "SuccessorArgument", "Arm", "Control"] {
            self.erase_by(name, &[0], &[key]);
        }
        for reg in op.regions() {
            self.erase_by("Binding", &[0], &[self.eq_val(reg.raw())]);
        }
        if let Some(edges) = branch_edges {
            for (edge, (block, slots)) in edges.into_iter().enumerate() {
                self.put(
                    "Successor",
                    vec![key, self.int(edge as i64)],
                    self.eq_val(block.raw()),
                );
                for (param, operand) in slots.into_iter().enumerate() {
                    self.put(
                        "SuccessorArgument",
                        vec![key, self.int(edge as i64), self.int(param as i64)],
                        self.int(operand as i64),
                    );
                }
            }
        }
        let gamma = op.clone().as_interface::<dyn crate::Gamma>();
        let theta = op.clone().as_interface::<dyn crate::Theta>();
        if let Some(g) = &gamma {
            let arms = g.arms();
            let binding = g.binding();
            for r in &arms {
                self.normalize_binding(*r, &binding);
            }
            for (case, r) in g.cases().into_iter().zip(&arms) {
                self.put(
                    "Arm",
                    vec![key, self.boolean(false), self.text(case.to_string())],
                    self.eq_val(r.raw()),
                );
            }
            if let Some(r) = arms.last() {
                self.put(
                    "Arm",
                    vec![key, self.boolean(true), self.text("")],
                    self.eq_val(r.raw()),
                );
            }
        }
        if let Some(t) = &theta {
            self.normalize_binding(t.body(), &t.binding());
        }
        if gamma.is_some() || theta.is_some() {
            let gamma_pred = gamma.as_ref().map_or(-1_i64, |g| g.predicate_slot() as i64);
            let theta_body = theta.as_ref().map(|t| t.body());
            let theta_pred = theta.as_ref().map_or(-1_i64, |t| t.predicate_slot() as i64);
            let mut engine = self.engine();
            let db = engine.database_mut();
            let body_reg = self.0.keys.encode_opt_region(db, theta_body);
            let row = [
                db.find(EggValue::new(id.raw())),
                db.base(gamma.is_some()),
                db.base(gamma_pred),
                db.base(theta.is_some()),
                body_reg,
                db.base(theta_pred),
                db.base(if theta.is_some() { "true" } else { "none" }.to_owned()),
            ];
            let table = db.table("Control").expect("Control table");
            db.insert(table, &row).expect("Control row");
        }
        if let Some(b) = op.as_interface::<dyn crate::RegionBinding>() {
            self.normalize_binding(b.region(), &b.binding());
        }
    }
    fn stored_attribute(&self, id: EggValue) -> AttributeValue {
        (*attribute_store::get(self, id)).clone()
    }
    fn attr_owner_op(&self, op: OpId) -> EggValue {
        let mut engine = self.engine();
        self.0.keys.encode_attr_op(engine.database_mut(), op)
    }
    fn attr_owner_block(&self, block: BlockId) -> EggValue {
        let mut engine = self.engine();
        self.0.keys.encode_attr_block(engine.database_mut(), block)
    }
    fn set_attribute(&self, owner: EggValue, name: &str, value: AttributeValue) {
        let handle = attribute_store::encode(self, value);
        self.put("Attribute", vec![owner, self.text(name)], handle);
    }
    fn attributes(&self, owner: EggValue) -> Vec<NamedAttribute> {
        self.indexed("Attribute", &[0], &[owner], &[])
            .into_iter()
            .map(|r| {
                NamedAttribute::new(self.intern(&self.string(r[1])), self.stored_attribute(r[2]))
            })
            .collect()
    }
    pub(crate) fn op_attributes(&self, op: OpId) -> Vec<NamedAttribute> {
        self.attributes(self.attr_owner_op(op))
    }
    pub(crate) fn block_attributes(&self, b: BlockId) -> Vec<NamedAttribute> {
        self.attributes(self.attr_owner_block(b))
    }
    pub(crate) fn op_attr_sym(&self, op: OpId, name: Sym) -> Option<AttributeValue> {
        self.lookup(
            "Attribute",
            RawValues(vec![self.attr_owner_op(op), self.text(self.resolve(name))]),
        )
        .map(|v| self.stored_attribute(v))
    }
    pub(crate) fn block_attr(&self, b: BlockId, name: &str) -> Option<AttributeValue> {
        self.lookup(
            stringify!(Attribute),
            RawValues(vec![self.attr_owner_block(b), self.text(name)]),
        )
        .map(|v| self.stored_attribute(v))
    }
    pub fn with_attr<R>(
        &self,
        op: OpId,
        name: &str,
        read: impl FnOnce(&AttributeValue) -> R,
    ) -> Option<R> {
        let id = self.lookup(
            stringify!(Attribute),
            RawValues(vec![self.attr_owner_op(op), self.text(name)]),
        )?;
        let value = attribute_store::get(self, id);
        Some(read(&value))
    }
    pub(crate) fn set_block_attr(&self, b: BlockId, name: &str, value: AttributeValue) {
        self.set_attribute(self.attr_owner_block(b), name, value);
    }
    pub fn create_value(&self, ty: TypeId, defining_op: Option<OpId>) -> Value {
        let id = self.fresh_value();
        let (def, slot) = match defining_op {
            Some(op) => (Defines::Result(op), self.op_results(op).len() as i64),
            None => (Defines::Unbound(id), 0),
        };
        self.write_value_record(ValueRow {
            id,
            ty: i64::from(ty.number()),
            def,
            slot,
            declared: -1,
        });
        Value::new(id, ty, defining_op)
    }
    fn define_value(&self, value: ValueId, definition: Defines, slot: usize) {
        self.edit_value_record(value, |r| {
            r.def = definition;
            r.slot = slot as i64;
            if !matches!(definition, Defines::Result(_) | Defines::Unbound(_)) {
                r.declared = r.ty;
            }
        });
    }
    pub fn add_operation(
        &self,
        insertion: crate::InsertionPoint,
        op: crate::operation::NewOp,
    ) -> OpHandle {
        let id = self.fresh_op();
        self.0.constructing.set(Some(id));
        OperationRow {
            id: id.raw(),
            kind: op.declaration,
            place: Place::Root,
            position: -1,
            display: -1,
            location: self.0.origin.get().map_or(-1, |s| i64::from(s.0)),
            support: None,
        }
        .write(self);
        for (slot, value) in op.operands.into_iter().enumerate() {
            self.set_op_operand(id, slot, value);
        }
        for (slot, v) in op.results.into_iter().enumerate() {
            self.define_value(v, Defines::Result(id), slot);
        }
        for (slot, r) in op.regions.into_iter().enumerate() {
            self.edit_record::<RegionRow>(r.raw(), |r| {
                r.owner = Some(id);
                r.slot = slot as i64;
            });
        }
        let owner = self.attr_owner_op(id);
        for attr in op.attributes {
            self.set_attribute(owner, &self.resolve(attr.name), attr.value);
        }
        self.0.constructing.set(None);
        self.insert(insertion, id);
        self.normalize_op(id);
        self.get_op(id)
    }
    pub fn op_location(&self, op: OpId) -> Option<crate::parse::Span> {
        u32::try_from(self.record::<OperationRow>(op.raw())?.location)
            .ok()
            .map(crate::parse::Span)
    }
    pub fn set_origin(&self, location: Option<crate::parse::Span>) -> Option<crate::parse::Span> {
        self.0.origin.replace(location)
    }
    pub(crate) fn retype_block_argument(&self, block: BlockId, index: usize, ty: TypeId) {
        if let Some(value) = self.block_arguments(block).get(index) {
            self.edit_value_record(value.id(), |r| {
                r.ty = i64::from(ty.number());
                r.declared = r.ty;
            });
        }
    }
    fn set_op_operand(&self, op: OpId, index: usize, value: ValueId) {
        self.put(
            "Operand",
            vec![self.eq_val(op.raw()), self.int(index as i64)],
            self.intern_operand_class(value),
        );
    }
    pub(crate) fn bind_forward_values(&self, bindings: &[(ValueId, ValueId)]) {
        if bindings.iter().all(|(old, new)| old == new) {
            return;
        }
        let mut engine = self.egraph();
        let mut program =
            fixups::Program::load_local(engine.database_mut(), &[]).expect("load fixups");
        for &(old, new) in bindings {
            if old != new {
                program
                    .insert_forward_ref((
                        fixups::ValueId::from_raw(old.number()),
                        fixups::ValueId::from_raw(new.number()),
                    ))
                    .expect("insert forward ref");
            }
        }
        program.bind_forward_values().expect("bind forward values");
        program.rebuild().expect("rebuild after forward bind");
    }
    pub(crate) fn resolve_asm_labels(&self, labels: &HashMap<String, BlockId>) {
        if labels.is_empty() {
            return;
        }
        let encoded: Vec<(String, i64)> = labels
            .iter()
            .map(|(name, &block)| {
                (
                    name.clone(),
                    attribute_store::encode_id(self, AttributeValue::Block(block)),
                )
            })
            .collect();
        let mut engine = self.egraph();
        let mut program =
            fixups::Program::load_local(engine.database_mut(), &[]).expect("load fixups");
        for (name, target) in encoded {
            program
                .insert_asm_label((name, target))
                .expect("insert asm label");
        }
        program.resolve_asm_labels().expect("resolve asm labels");
        program.rebuild().expect("rebuild after asm label resolve");
    }
    pub(crate) fn apply_module_merge(
        &self,
        erase: &[OpId],
        placements: &[(OpId, BlockId, i64)],
        moved_roots: &[OpId],
        type_renames: &[(TypeId, TypeId)],
        attr_renames: &[(OpId, String, AttributeValue)],
    ) {
        if erase.is_empty()
            && placements.is_empty()
            && moved_roots.is_empty()
            && type_renames.is_empty()
            && attr_renames.is_empty()
        {
            return;
        }
        let encoded_attrs: Vec<(OpId, String, i64)> = attr_renames
            .iter()
            .map(|(op, name, value)| {
                (
                    *op,
                    name.clone(),
                    attribute_store::encode_id(self, value.clone()),
                )
            })
            .collect();
        let mut engine = self.egraph();
        let mut program =
            fixups::Program::load_local(engine.database_mut(), &[]).expect("load fixups");
        for &op in erase {
            program
                .insert_merge_erase((fixups::OperationId::from_raw(op.number()),))
                .expect("insert merge erase");
        }
        for &(op, block, position) in placements {
            program
                .insert_merge_place((
                    fixups::OperationId::from_raw(op.number()),
                    fixups::BlockId::from_raw(block.number()),
                    position,
                ))
                .expect("insert merge place");
        }
        for &op in moved_roots {
            program
                .insert_merge_moved_root((fixups::OperationId::from_raw(op.number()),))
                .expect("insert merge moved root");
        }
        for &(old, new) in type_renames {
            let new_raw = i64::from(new.number());
            program
                .insert_merge_type_rename((i64::from(old.number()), new_raw, new_raw))
                .expect("insert merge type rename");
        }
        for (op, name, handle) in encoded_attrs {
            program
                .insert_merge_attr_rename((
                    fixups::OperationId::from_raw(op.number()),
                    name,
                    handle,
                ))
                .expect("insert merge attr rename");
        }
        program.merge_modules().expect("merge modules");
        program.rebuild().expect("rebuild after module merge");
    }
    pub fn create_region(&self) -> RegionHandle {
        let id = self.fresh_region();
        RegionRow {
            id: id.raw(),
            mode: "cfg".into(),
            owner: None,
            slot: -1,
            entry: None,
        }
        .write(self);
        self.get_region(id)
    }
    pub(crate) fn set_region_nodes(
        &self,
        region: RegionId,
        ports: Vec<Value>,
        ops: Vec<OpId>,
        results: Vec<ValueId>,
    ) {
        self.edit_record::<RegionRow>(region.raw(), |r| r.mode = "graph".into());
        for (slot, value) in ports.into_iter().enumerate() {
            self.define_value(value.id(), Defines::RegionPort(region), slot);
        }
        self.set_region_results(region, results);
        for op in ops {
            self.insert(crate::InsertionPoint::Region(region), op);
        }
    }
    pub fn insertion_point(&self, op: OpId) -> crate::InsertionPoint {
        use crate::InsertionPoint;
        if let Some(region) = self.parent_nodes_region(op) {
            return InsertionPoint::Region(region);
        }
        match self.parent_block(op) {
            Some(block) => InsertionPoint::Block {
                block,
                position: self
                    .members(Place::Block(block), 3)
                    .iter()
                    .take_while(|&&held| held != op)
                    .count(),
            },
            None => InsertionPoint::Root,
        }
    }

    pub fn insert(&self, insertion: crate::InsertionPoint, op: OpId) {
        use crate::InsertionPoint;
        match insertion {
            InsertionPoint::Root => self.place(op, Placement::Root),
            InsertionPoint::Region(region) => {
                let (position, _) = self.member_tail(Place::Graph(region));
                self.place(op, Placement::Graph(region, position));
            }
            InsertionPoint::Block {
                block,
                mut position,
            } => {
                let mut ops = self.members(Place::Block(block), 3);
                if let Some(previous) = ops.iter().position(|&held| held == op) {
                    ops.remove(previous);
                    position -= usize::from(previous < position);
                }
                ops.insert(position, op);
                self.set_block_ops(block, ops);
            }
        }
    }
    fn place(&self, op: OpId, placement: Placement) {
        self.edit_record::<OperationRow>(op.raw(), |row| {
            let (place, position) = match placement {
                Placement::Root => (Place::Root, -1),
                Placement::Block(block, slot) => (Place::Block(block), slot as i64),
                Placement::Graph(region, display) => {
                    row.display = display as i64;
                    (Place::Graph(region), -1)
                }
            };
            row.place = place;
            row.position = position;
        });
    }
    fn set_region_results(&self, region: RegionId, results: Vec<ValueId>) {
        for row in self.indexed("Yield", &[0], &[self.eq_val(region.raw())], &[]) {
            self.delete("Yield", row[..2].to_vec());
        }
        for (slot, value) in results.into_iter().enumerate() {
            self.put(
                "Yield",
                vec![self.eq_val(region.raw()), self.int(slot as i64)],
                self.intern_operand_class(value),
            );
        }
        if let Some(owner) = self.region_parent_op(region) {
            self.normalize_op(owner);
        }
    }
    pub fn create_block(&self, arguments: Vec<Value>) -> BlockHandle {
        let id = self.fresh_block();
        BlockRow {
            id: id.raw(),
            region: None,
            layout: 0,
        }
        .write(self);
        for (slot, value) in arguments.into_iter().enumerate() {
            self.define_value(value.id(), Defines::BlockArgument(id), slot);
        }
        self.get_block(id)
    }
    pub(crate) fn add_block_to_region(&self, region: RegionId, block: BlockId) {
        let slot = self.region_blocks(region).len();
        self.edit_record::<BlockRow>(block.raw(), |r| {
            r.region = Some(region);
            r.layout = slot as i64;
        });
        if slot == 0 {
            self.edit_record::<RegionRow>(region.raw(), |r| r.entry = Some(block));
        }
    }
    fn set_block_ops(&self, block: BlockId, ops: Vec<OpId>) {
        for (slot, op) in ops.into_iter().enumerate() {
            self.place(op, Placement::Block(block, slot));
        }
    }
    pub(crate) fn append_result(&self, op: OpId, ty: TypeId) -> ValueId {
        let value = self.create_value(ty, None).id();
        self.define_value(value, Defines::Result(op), self.op_results(op).len());
        value
    }
}

impl Default for Context {
    fn default() -> Self {
        Context::with_default_dialects()
    }
}

impl<I: GetFromContext> ContextIterator<I> {
    pub fn new(context: Context, elements: Vec<I>) -> Self {
        Self {
            context,
            elements,
            current_front: 0,
        }
    }
}

impl<I: GetFromContext> Iterator for ContextIterator<I> {
    type Item = I::Item;

    fn next(&mut self) -> Option<Self::Item> {
        if self.current_front == self.elements.len() {
            None
        } else {
            let element = self.elements[self.current_front].get_from_context(&self.context);
            self.current_front += 1;
            Some(element)
        }
    }
}

impl<I: GetFromContext> ExactSizeIterator for ContextIterator<I> {
    fn len(&self) -> usize {
        self.elements.len()
    }
}
