use std::{
    any::{Any, TypeId},
    collections::HashMap,
    panic::panic_any,
    rc::Rc,
    sync::Arc,
};

use tir_egglog::NativeIdentity;

use crate::{
    Dialect, Error, OpHandle, Operation, OperationParser, TypeId as TirTypeId,
    backend::regalloc::RegClassId,
    ir_formatter::IRFormatter,
    schema::{OP_SCHEMAS, OpSchema},
    ty::{Name, Spellings, Terms, TypeArg, TypeParser, TypeSpelling},
};

type InterfaceConverter<I> = fn(OpHandle) -> Box<I>;

fn convert_interface<Op, I>(instance: OpHandle) -> Box<I>
where
    Op: crate::operation::ImplementsOpInterface<I>,
    I: ?Sized + 'static,
{
    Box::new(Op::from_op_instance(instance)).into_interface()
}

struct InterfaceRegistration {
    kind: NativeIdentity,
    interface: TypeId,
    convert: &'static dyn Any,
}

impl InterfaceRegistration {
    fn key(&self) -> (NativeIdentity, TypeId) {
        (self.kind, self.interface)
    }
}

/// Dialect, operation-interface, register-class, and type-spelling registry.
pub struct Registry {
    dialects: HashMap<&'static str, Arc<dyn Dialect>>,
    reg_classes: HashMap<(Name, Name), RegClassId>,
    spellings: Spellings,
    core_types: bool,
    op_interfaces: Vec<InterfaceRegistration>,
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
            core_types: false,
            op_interfaces: Vec::new(),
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
        self.reg_classes.entry(key).or_insert(class);
    }

    pub fn resolve_reg_class(&self, name: &str) -> Option<RegClassId> {
        self.reg_classes
            .values()
            .filter(|class| class.name() == name)
            .min_by_key(|class| class.dialect())
            .copied()
    }

    pub(crate) fn reg_class(&self, target: Name, class: Name) -> Option<RegClassId> {
        self.reg_classes.get(&(target, class)).copied()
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

    pub fn get_type_parser(&self, dialect: &str, name: &str) -> Result<TypeParser, Error> {
        if let Some(parser) = self.spellings.parser(dialect, name) {
            return Ok(parser);
        }
        if self.dialects.contains_key(dialect) {
            Err(Error::UnknownType(dialect.to_string(), name.to_string()))
        } else {
            Err(Error::UnknownDialect(dialect.to_string()))
        }
    }

    pub fn is_variadic_tail(&self, ty: TirTypeId) -> bool {
        self.spellings.is_variadic_tail(ty)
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
        self.print_type(ty, &mut fmt)
            .expect("type print must succeed");
        out
    }

    pub fn type_arg_to_string(&self, arg: &TypeArg, names: &[String]) -> String {
        let mut out = String::new();
        let mut fmt = IRFormatter::new(&mut out);
        fmt.set_type_params(names.to_vec());
        self.spellings
            .print_arg(arg, &mut fmt)
            .expect("type print must succeed");
        out
    }

    pub fn register_operation_interface<Op, I>(&mut self)
    where
        Op: crate::operation::ImplementsOpInterface<I>,
        I: ?Sized + 'static,
    {
        check_registered_operation::<Op>();
        let kind = Op::native_identity();
        let interface = TypeId::of::<I>();
        if let Err(index) = self
            .op_interfaces
            .binary_search_by_key(&(kind, interface), InterfaceRegistration::key)
        {
            self.op_interfaces.insert(
                index,
                InterfaceRegistration {
                    kind,
                    interface,
                    convert: const { &(convert_interface::<Op, I> as InterfaceConverter<I>) },
                },
            );
        }
    }

    pub(crate) fn find_op_interface<I: ?Sized + 'static>(
        &self,
        kind: &NativeIdentity,
    ) -> Option<InterfaceConverter<I>> {
        let key = (*kind, TypeId::of::<I>());
        let index = self
            .op_interfaces
            .binary_search_by_key(&key, InterfaceRegistration::key)
            .ok()?;
        self.op_interfaces[index].convert.downcast_ref().copied()
    }
}

pub(crate) fn schema_for_kind(kind: NativeIdentity) -> Option<&'static OpSchema> {
    OP_SCHEMAS
        .iter()
        .find(|schema| (schema.declaration)() == kind)
}

pub(crate) fn check_registered_operation<T: Operation>() {
    if schema_for_kind(T::native_identity()).is_none() {
        panic_any(Error::UnknownOperation(T::dialect().into(), T::name().into()).to_string());
    }
}

pub(crate) fn resolve_native_operation(identity: (&str, &str)) -> Option<NativeIdentity> {
    OP_SCHEMAS
        .iter()
        .find(|schema| (schema.dialect, schema.name) == identity)
        .map(|schema| (schema.declaration)())
}

pub(crate) fn operation_factory(
    kind: NativeIdentity,
) -> Option<fn(OpHandle) -> Box<dyn Operation>> {
    schema_for_kind(kind).map(|schema| schema.construct)
}
