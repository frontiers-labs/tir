//! The compiled contract and registered interfaces for each operation kind.
use super::Context;
use crate::operation::OpInterfaceConverter;
use crate::schema::OP_SCHEMAS;
use std::any::TypeId;
use std::collections::HashMap;

#[derive(Clone, Copy)]
pub(super) struct InterfaceRegistration {
    dialect: &'static str,
    name: &'static str,
    interface: TypeId,
    convert: OpInterfaceConverter,
}

pub(super) fn default_declarations() -> HashMap<String, (&'static str, &'static str)> {
    OP_SCHEMAS
        .iter()
        .map(|schema| {
            (
                format!("{}.{}", schema.dialect, schema.name),
                (schema.dialect, schema.name),
            )
        })
        .collect()
}

impl Context {
    pub(crate) fn register_op_name(&self, dialect: &'static str, name: &'static str) {
        self.registry_mut()
            .op_declarations
            .entry(format!("{dialect}.{name}"))
            .or_insert((dialect, name));
    }

    pub(crate) fn op_identity(&self, op: crate::OpId) -> (&'static str, &'static str) {
        let kind = self.operation_kind(op).expect("live operation");
        *self
            .registry()
            .op_declarations
            .get(&kind)
            .expect("registered operation kind")
    }

    pub fn register_op_interface<I: ?Sized + 'static>(
        &self,
        dialect: &'static str,
        op_name: &'static str,
        converter: OpInterfaceConverter,
    ) {
        self.register_op_name(dialect, op_name);
        let mut registry = self.registry_mut();
        let key = (dialect, op_name, TypeId::of::<I>());
        if !registry
            .op_interfaces
            .iter()
            .any(|entry| (entry.dialect, entry.name, entry.interface) == key)
        {
            registry.op_interfaces.push(InterfaceRegistration {
                dialect,
                name: op_name,
                interface: TypeId::of::<I>(),
                convert: converter,
            });
        }
    }

    pub(crate) fn find_op_interface<I: ?Sized + 'static>(
        &self,
        kind: &str,
    ) -> Option<OpInterfaceConverter> {
        let (dialect, name) = *self.registry().op_declarations.get(kind)?;
        let target = TypeId::of::<I>();
        self.registry()
            .op_interfaces
            .iter()
            .find(|entry| {
                entry.dialect == dialect && entry.name == name && entry.interface == target
            })
            .map(|entry| entry.convert)
    }
}
