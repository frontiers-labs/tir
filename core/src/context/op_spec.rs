use std::{any::TypeId, panic::panic_any};

use tir_egglog::{EGraph, NativeIdentity};

use super::Context;
use crate::{
    Error, OpHandle, OpId, Operation,
    operation::OpInterfaceConverter,
    schema::{OP_SCHEMAS, OpSchema},
};

#[derive(Clone, Copy)]
pub(super) struct InterfaceRegistration {
    kind: NativeIdentity,
    interface: TypeId,
    convert: OpInterfaceConverter,
}

impl InterfaceRegistration {
    fn key(&self) -> (NativeIdentity, TypeId) {
        (self.kind, self.interface)
    }
}

pub(super) fn bind_native(engine: &mut EGraph) {
    let db = engine.database_mut();
    for schema in OP_SCHEMAS {
        if let Err(error) = (schema.bind)(db) {
            panic_any(error.to_string());
        }
    }
}

fn schema_for_kind(kind: NativeIdentity) -> Option<&'static OpSchema> {
    OP_SCHEMAS
        .iter()
        .find(|schema| (schema.declaration)() == kind)
}

impl Context {
    pub(crate) fn register_operation<T: Operation>(&self) {
        if schema_for_kind(T::native_identity()).is_none() {
            panic_any(Error::UnknownOperation(T::dialect().into(), T::name().into()).to_string());
        }
    }

    pub(crate) fn resolve_native_operation(
        &self,
        identity: (&str, &str),
    ) -> Option<NativeIdentity> {
        OP_SCHEMAS
            .iter()
            .find(|schema| (schema.dialect, schema.name) == identity)
            .map(|schema| (schema.declaration)())
    }

    pub(crate) fn op_identity(&self, op: OpId) -> (&'static str, &'static str) {
        let kind = self
            .operation_kind(op)
            .unwrap_or_else(|| panic_any(op.number().to_string()));
        let schema = schema_for_kind(kind).unwrap_or_else(|| panic_any(kind.as_str()));
        (schema.dialect, schema.name)
    }

    pub(super) fn operation_factory(
        &self,
        kind: NativeIdentity,
    ) -> Option<fn(OpHandle) -> Box<dyn Operation>> {
        schema_for_kind(kind).map(|schema| schema.construct)
    }

    pub(super) fn install_op_interface<I: ?Sized + 'static>(
        &self,
        kind: NativeIdentity,
        convert: OpInterfaceConverter,
    ) {
        self.add_interface(InterfaceRegistration {
            kind,
            interface: TypeId::of::<I>(),
            convert,
        });
    }

    fn add_interface(&self, entry: InterfaceRegistration) {
        let mut registry = self.registry_mut();
        let registrations = &mut registry.op_interfaces;
        if let Err(index) =
            registrations.binary_search_by_key(&entry.key(), InterfaceRegistration::key)
        {
            registrations.insert(index, entry);
        }
    }

    pub(super) fn find_op_interface<I: ?Sized + 'static>(
        &self,
        kind: &NativeIdentity,
    ) -> Option<OpInterfaceConverter> {
        let registry = self.registry();
        let registrations = &registry.op_interfaces;
        let key = (*kind, TypeId::of::<I>());
        let index = registrations
            .binary_search_by_key(&key, InterfaceRegistration::key)
            .ok()?;
        Some(registrations[index].convert)
    }

    pub(crate) fn kind_has_interface<I: ?Sized + 'static>(&self, kind: &NativeIdentity) -> bool {
        self.find_op_interface::<I>(kind).is_some()
    }
}
