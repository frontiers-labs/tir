use std::{
    any::{Any, TypeId},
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
    dialects: HashMap<&'static str, Arc<dyn Dialect>>,
    reg_classes: HashMap<(Name, Name), RegClassId>,
    spellings: Spellings,
    expr_parsers: HashMap<&'static str, ExprParser>,
    expr_printers: HashMap<&'static str, ExprPrinter>,
    core_types: bool,
    op_interfaces:
        HashMap<(NativeIdentity, TypeId), &'static (dyn Any + Send + Sync), FxBuildHasher>,
}

impl AsRef<Terms> for Registry {
    fn as_ref(&self) -> &Terms {
        self.terms()
    }
}

impl Registry {
    pub(crate) fn new(terms: Rc<Terms>) -> Self {
        Self {
            dialects: HashMap::new(),
            reg_classes: HashMap::new(),
            spellings: Spellings::new(terms),
            expr_parsers: HashMap::new(),
            expr_printers: HashMap::new(),
            core_types: false,
            op_interfaces: HashMap::default(),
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
