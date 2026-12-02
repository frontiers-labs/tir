//! Shared symbolic types and machine instruction value helpers.

use crate::{OpId, TypeId};

pub use tir_symbolic::lang::{
    AtomicRmwOp, BuildError, Continuation, MemOrdering, Memory, SCALAR_OPS, ScalarOp,
    SemBuilderHooks, SemExpr, SmtTemplate, StateAccessKind, StateFieldKind, StateFieldSchema,
    StateResourceKind, SymKind, SymPayload, TypeError, TypeUnifier, Value, WidthRule, build,
    canonicalize_for_selection, execute, execute_pure, execute_with_memory, infer_types,
    infer_widths, op_kind, op_name, parse, scalar_op, scalar_op_named,
};

pub use tir_symbolic::sem::{
    EquivalenceOracle, ExtendSemBytes, FuzzOracle, ProofOutcome, SemBlobBuilder, SemOp,
    SemPayloadDesc, SmtOracle, UnsupportedReason, confirm_bool_via_if,
    confirm_extension_via_shifts, decode_sem_ops, float_payload, int_payload,
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NodeMeta {
    pub original_op: Option<OpId>,
    pub actual_type: Option<TypeId>,
}

/// The post-order graph core builds semantic expressions into: the shared
/// [`tir_symbolic::sem::SemGraph`] annotated with [`NodeMeta`], so a node can
/// carry its originating op and inferred type.
pub type SemGraph = tir_symbolic::sem::SemGraph<NodeMeta>;

// ── APInt boundary helpers ──────────────────────────────────────────────────
//
// These let TMDL-generated backend code construct and consume sem values without
// naming `tir-adt` directly.

/// A signed integer interpreter value of the given width.
pub fn int_value_signed(width: u32, value: i64) -> Value {
    Value::Int(tir_adt::APInt::new_signed(u64::from(width), value))
}

/// An unsigned integer interpreter value of the given width.
pub fn int_value(width: u32, value: u64) -> Value {
    Value::Int(tir_adt::APInt::new(u64::from(width), value))
}

/// Wrap a machine-register `APInt` (e.g. from `MachineContext::read_register`) as
/// an interpreter value.
pub fn value_from_register(v: tir_adt::APInt) -> Value {
    Value::Int(v)
}

/// Wrap raw register byte lanes (e.g. a vector register from
/// `MachineContext::read_register_bits`) as an interpreter value; behaviors then
/// split it into lanes.
pub fn value_from_raw_bits(v: tir_adt::RawBits) -> Value {
    Value::RawBits(v)
}
