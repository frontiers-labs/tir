use std::{
    any::{Any, TypeId},
    cell::RefCell,
    collections::HashMap,
    rc::Rc,
    sync::{Arc, OnceLock},
};

use tir_adt::FxBuildHasher;

use crate::{
    Dialect, Error, NativeIdentity, OpHandle, OperationParser, TypeId as TirTypeId,
    backend::regalloc::RegClassId,
    expr::{ExprParser, ExprPrinter, ExprSpelling},
    ir_formatter::IRFormatter,
    schema::{META_KEYS, OP_SCHEMAS, OpSchema},
    ty::{Name, Spellings, Terms, TypeArg, TypeParser, TypeSpelling},
};

type InterfaceConverter<I> = fn(OpHandle) -> Box<I>;

pub fn convert_interface<Op, I>(instance: OpHandle) -> Box<I>
where
    Op: crate::operation::ImplementsOpInterface<I>,
    I: ?Sized + 'static,
{
    Box::new(Op::from_op_instance(instance)).into_interface()
}

/// Dialect, operation-interface, register-class, type-spelling, and
/// expression-spelling registry.
pub struct Registry {
    dialects: HashMap<&'static str, Arc<dyn Dialect>, FxBuildHasher>,
    reg_classes: HashMap<(Name, Name), RegClassId, FxBuildHasher>,
    spellings: Spellings,
    expr_parsers: HashMap<&'static str, ExprParser, FxBuildHasher>,
    expr_printers: HashMap<&'static str, ExprPrinter, FxBuildHasher>,
    core_types: bool,
    op_interfaces:
        HashMap<(NativeIdentity, TypeId), &'static (dyn Any + Send + Sync), FxBuildHasher>,
    reg_class_sym_cache:
        RefCell<HashMap<(tir_adt::Sym, tir_adt::Sym), Option<RegClassId>, FxBuildHasher>>,
    reg_class_str_id_cache: RefCell<HashMap<(u32, u32), Option<RegClassId>, FxBuildHasher>>,
}

impl AsRef<Terms> for Registry {
    fn as_ref(&self) -> &Terms {
        self.terms()
    }
}

impl Registry {
    pub(crate) fn new(terms: Rc<Terms>) -> Self {
        Self {
            dialects: HashMap::default(),
            reg_classes: HashMap::default(),
            spellings: Spellings::new(terms),
            expr_parsers: HashMap::default(),
            expr_printers: HashMap::default(),
            core_types: false,
            op_interfaces: HashMap::default(),
            reg_class_sym_cache: RefCell::new(HashMap::default()),
            reg_class_str_id_cache: RefCell::new(HashMap::default()),
        }
    }

    pub fn terms(&self) -> &Terms {
        self.spellings.terms()
    }

    pub fn register_dialect<D: Dialect>(&mut self) {
        let mut dialect = D::new();
        Arc::<dyn Dialect>::get_mut(&mut dialect)
            .unwrap()
            .register_operations(self);
        Arc::<dyn Dialect>::get_mut(&mut dialect)
            .unwrap()
            .register_types(self);
        self.dialects.insert(D::name(), dialect);
    }

    pub fn find_dialect<D: Dialect>(&self) -> Option<Arc<D>> {
        self.dialects.get(D::name()).cloned().and_then(|d| {
            let d: Arc<dyn Any + Send + Sync> = d;
            d.downcast::<D>().ok()
        })
    }

    pub fn get_parser(&self, dialect: &str, name: &str) -> Result<OperationParser, Error> {
        let dialect = self
            .dialects
            .get(dialect)
            .ok_or_else(|| Error::UnknownDialect(dialect.to_string()))?;
        dialect.get_parser(name)
    }

    pub fn register_expr_spelling(&mut self, spelling: ExprSpelling) {
        self.expr_parsers.insert(spelling.name, spelling.parse);
        self.expr_printers.insert(spelling.name, spelling.print);
    }

    pub fn expr_parser(&self, name: &str) -> Option<ExprParser> {
        self.expr_parsers.get(name).copied()
    }

    pub fn expr_printer(&self, name: &str) -> Option<ExprPrinter> {
        self.expr_printers.get(name).copied()
    }

    pub(crate) fn declare_core_types(&mut self) {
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
        self.core_types = true;
    }

    pub(crate) fn core_type_names(&self) -> Option<&'static [&'static str]> {
        self.core_types
            .then_some(&["struct", "variant", "union", "array"])
    }

    pub fn register_reg_classes(
        &mut self,
        classes: &'static [crate::backend::regalloc::RegClassInfo],
    ) {
        let spelling = crate::backend::RegClassType::spelling(self.terms());
        self.register_type("backend", &spelling);
        for class in classes {
            self.note_reg_class(RegClassId::new(class));
        }
    }

    pub(crate) fn note_reg_class(&mut self, class: RegClassId) {
        let terms = self.terms();
        let key = (terms.name(class.dialect()), terms.name(class.name()));
        self.reg_classes.insert(key, class);
        self.reg_class_sym_cache.borrow_mut().clear();
    }

    pub(crate) fn find_reg_class_str_ids(
        &self,
        table_cell: &std::cell::RefCell<graphlog_core::Table>,
        dialect_sid: u32,
        name_sid: u32,
    ) -> Option<RegClassId> {
        if let Some(&cached) = self
            .reg_class_str_id_cache
            .borrow()
            .get(&(dialect_sid, name_sid))
        {
            return cached;
        }
        let mut fallback: Option<(String, String)> = None;
        let mut found = {
            let table = table_cell.borrow();
            if let (Some(dialect_str), Some(name_str)) = (
                table.resolve_string(dialect_sid),
                table.resolve_string(name_sid),
            ) {
                let mut hit = None;
                for reg_tbl in crate::backend::regalloc::REG_CLASS_TABLES {
                    if let Some(class) = reg_tbl
                        .iter()
                        .find(|c| c.dialect == dialect_str && c.name == name_str)
                    {
                        hit = Some(RegClassId::new(class));
                        break;
                    }
                }
                if hit.is_none() && !self.reg_classes.is_empty() {
                    fallback = Some((dialect_str.to_owned(), name_str.to_owned()));
                }
                hit
            } else {
                None
            }
        };
        if let Some((d_str, c_str)) = fallback {
            let d_name = self.terms().name(&d_str);
            let c_name = self.terms().name(&c_str);
            found = self.reg_classes.get(&(d_name, c_name)).copied();
        }
        self.reg_class_str_id_cache
            .borrow_mut()
            .insert((dialect_sid, name_sid), found);
        found
    }

    pub(crate) fn find_reg_class_syms(
        &self,
        dialect: tir_adt::Sym,
        name: tir_adt::Sym,
    ) -> Option<RegClassId> {
        if let Some(&cached) = self.reg_class_sym_cache.borrow().get(&(dialect, name)) {
            return cached;
        }
        let mut found = self
            .terms()
            .with_symbol_texts_2(dialect, name, |dialect_str, name_str| {
                for table in crate::backend::regalloc::REG_CLASS_TABLES {
                    if let Some(class) = table
                        .iter()
                        .find(|c| c.dialect == dialect_str && c.name == name_str)
                    {
                        return Some(RegClassId::new(class));
                    }
                }
                None
            });
        if found.is_none() && !self.reg_classes.is_empty() {
            let dialect_name = self.terms().name(&self.terms().symbol_text(dialect));
            let class_name = self.terms().name(&self.terms().symbol_text(name));
            found = self.reg_classes.get(&(dialect_name, class_name)).copied();
        }
        self.reg_class_sym_cache
            .borrow_mut()
            .insert((dialect, name), found);
        found
    }

    pub fn find_reg_class(&self, dialect: Name, name: Name) -> Option<RegClassId> {
        if let Some(&class) = self.reg_classes.get(&(dialect, name)) {
            return Some(class);
        }
        let terms = self.terms();
        let dialect_str = terms.name_text(dialect);
        let name_str = terms.name_text(name);
        for table in crate::backend::regalloc::REG_CLASS_TABLES {
            if let Some(class) = table
                .iter()
                .find(|c| c.dialect == dialect_str && c.name == name_str)
            {
                return Some(RegClassId::new(class));
            }
        }
        None
    }

    pub fn register_type(&mut self, dialect: &'static str, spelling: &TypeSpelling) {
        self.spellings.register(dialect, spelling);
    }

    pub fn register_type_parser(
        &mut self,
        dialect: &'static str,
        key: &'static str,
        parser: TypeParser,
    ) {
        self.spellings.register_parser(dialect, key, parser);
    }

    pub fn type_parser(&self, dialect: &str, mnemonic: &str) -> Option<TypeParser> {
        self.spellings.parser(dialect, mnemonic)
    }

    pub fn print_type(
        &self,
        ty: TirTypeId,
        fmt: &mut IRFormatter<'_>,
    ) -> Result<(), std::fmt::Error> {
        self.spellings.print(ty, fmt)
    }

    pub fn type_to_string(&self, ty: TirTypeId) -> String {
        let mut out = String::new();
        let mut fmt = IRFormatter::new(&mut out);
        let _ = self.print_type(ty, &mut fmt);
        out
    }

    pub fn register_op_interface<Op, I>(&mut self)
    where
        Op: crate::operation::ImplementsOpInterface<I>,
        I: ?Sized + 'static,
    {
        let key = (Op::native_identity(), TypeId::of::<I>());
        let converter: &'static InterfaceConverter<I> = Box::leak(Box::new(
            convert_interface::<Op, I> as InterfaceConverter<I>,
        ));
        self.op_interfaces.insert(key, converter);
    }

    pub(crate) fn find_op_interface<I: ?Sized + 'static>(
        &self,
        kind: NativeIdentity,
    ) -> Option<InterfaceConverter<I>> {
        if let Some(schema) = kind.schema() {
            let tid = TypeId::of::<I>();
            if tid == TypeId::of::<dyn crate::backend::MachineInstruction>() {
                if let Some(f) = schema.machine_instruction {
                    return (&f as &dyn Any)
                        .downcast_ref::<InterfaceConverter<I>>()
                        .copied();
                }
            } else if tid == TypeId::of::<dyn crate::ResourceEffects>() {
                if let Some(f) = schema.resource_effects {
                    return (&f as &dyn Any)
                        .downcast_ref::<InterfaceConverter<I>>()
                        .copied();
                }
            } else if tid == TypeId::of::<dyn crate::Terminator>()
                && let Some(f) = schema.terminator
            {
                return (&f as &dyn Any)
                    .downcast_ref::<InterfaceConverter<I>>()
                    .copied();
            }
        }
        if let Some(converter) = self.op_interfaces.get(&(kind, TypeId::of::<I>())) {
            return converter.downcast_ref::<InterfaceConverter<I>>().copied();
        }
        global_op_interfaces()
            .get(&(kind, TypeId::of::<I>()))
            .and_then(|converter| converter.downcast_ref::<InterfaceConverter<I>>().copied())
    }
}

/// Map from `(NativeIdentity, interface_type_id)` to a type-erased interface converter.
pub type OpInterfaceMap =
    HashMap<(NativeIdentity, TypeId), &'static (dyn Any + Send + Sync), FxBuildHasher>;

/// Static link-time entry pairing an operation declaration with an interface converter.
pub struct OpInterfaceRegistration {
    pub declaration: fn() -> NativeIdentity,
    pub interface_id: fn() -> TypeId,
    pub converter: &'static (dyn Any + Send + Sync),
}

/// Link-time registry of operation interface bindings registered via [`crate::register_op_interface!`].
#[linkme::distributed_slice]
pub static OP_INTERFACE_REGISTRATIONS: [OpInterfaceRegistration];

fn global_op_interfaces() -> &'static OpInterfaceMap {
    static MAP: OnceLock<OpInterfaceMap> = OnceLock::new();
    MAP.get_or_init(|| {
        let mut map = HashMap::with_capacity_and_hasher(
            OP_INTERFACE_REGISTRATIONS.len(),
            FxBuildHasher::default(),
        );
        for reg in OP_INTERFACE_REGISTRATIONS {
            map.insert(((reg.declaration)(), (reg.interface_id)()), reg.converter);
        }
        map
    })
}

/// Look up an operation's link-time schema by its unforgeable [`NativeIdentity`].
pub fn schema_for_kind(kind: NativeIdentity) -> Option<&'static OpSchema> {
    if let Some(schema) = kind.schema() {
        return Some(schema);
    }
    static BY_KIND: OnceLock<HashMap<NativeIdentity, &'static OpSchema, FxBuildHasher>> =
        OnceLock::new();
    let map = BY_KIND.get_or_init(|| {
        let mut map = HashMap::with_capacity_and_hasher(OP_SCHEMAS.len(), FxBuildHasher::default());
        for schema in OP_SCHEMAS {
            map.entry((schema.declaration)()).or_insert(schema);
        }
        map
    });
    map.get(&kind).copied()
}

/// Look up a declared typed metadata key descriptor by name.
pub fn meta_key_for_name(name: &str) -> Option<&'static crate::ir_schema::MetaKeyDesc> {
    static BY_NAME: OnceLock<
        HashMap<&'static str, &'static crate::ir_schema::MetaKeyDesc, FxBuildHasher>,
    > = OnceLock::new();
    let map = BY_NAME.get_or_init(|| META_KEYS.iter().map(|&k| (k.name, k)).collect());
    map.get(name).copied()
}
