//! Static IR descriptors emitted once by core's `impl Emit<Rust>` in `core/defs/lib.glog`.
//!
//! Dialects never write Rust lowering code. They declare `Operation`, `Type`, and
//! `MetaKey` values in `.glog`, and core's `Emit<Rust>` lowers them into these
//! `const`-constructible descriptors.

/// Const-friendly slice constructor emitted by `impl<A> Emit<Rust> for List<A>`.
#[macro_export]
macro_rules! slice {
    ($($elem:expr),* $(,)?) => {
        &[$($elem),*]
    };
}

/// Const-promoted reference helpers for recursive descriptor variants.
#[macro_export]
macro_rules! child_arg {
    ($ty:expr) => {
        $crate::ir_schema::TypeArgDesc::Child(&$ty)
    };
}

#[macro_export]
macro_rules! opt_ty {
    ($inner:expr) => {
        $crate::ir_schema::ExprTyDesc::Option(&$inner)
    };
}

#[macro_export]
macro_rules! list_ty {
    ($inner:expr) => {
        $crate::ir_schema::ExprTyDesc::List(&$inner)
    };
}

/// Registers a static [`MetaKeyDesc`] in TIR's `META_KEYS` distributed slice.
#[macro_export]
macro_rules! register_meta_key {
    ($ident:ident, $_expr:expr) => {
        const _: () = {
            #[::tir::linkme::distributed_slice(::tir::META_KEYS)]
            #[linkme(crate = ::tir::linkme)]
            static KEY: &'static ::tir::ir_schema::MetaKeyDesc = &$ident;
        };
    };
}

pub use crate::{child_arg, list_ty, opt_ty, register_meta_key, slice};

/// Type argument descriptor.
///
/// For [`TypeArgDesc::Nat`], non-negative values encode literal natural numbers
/// (`0, 1, 32, 64, ...`) and negative values encode polymorphic `Nat` binders
/// (`-(level + 1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeArgDesc {
    Nat(i64),
    Symbol(&'static str),
    Child(&'static TypeDesc),
    List(&'static [TypeArgDesc]),
}

impl TypeArgDesc {
    /// Decodes a `Nat` argument as either `Ok(literal)` or `Err(binder_level)`.
    #[inline]
    pub const fn decode_nat(raw: i64) -> Result<u64, u32> {
        if raw >= 0 {
            Ok(raw as u64)
        } else {
            Err((-raw - 1) as u32)
        }
    }
}

/// Polymorphic TIR type descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeDesc {
    Named(&'static str, &'static [TypeArgDesc]),
    Var(u32),
    Variadic(u32),
}

/// Polymorphic operand/metadata expression type descriptor (`ExprTy`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExprTyDesc {
    Ir(TypeDesc),
    Int,
    Bits,
    Bool,
    String,
    Type,
    Block,
    Region,
    Option(&'static ExprTyDesc),
    List(&'static ExprTyDesc),
    Term(&'static str),
}

/// Named typed operand port descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortDesc {
    pub name: &'static str,
    pub ty: ExprTyDesc,
}

impl PortDesc {
    pub const fn new(name: &'static str, ty: ExprTyDesc) -> Self {
        Self { name, ty }
    }
}

/// Typed key-value metadata schema descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MetaKeyDesc {
    pub name: &'static str,
    pub ty: ExprTyDesc,
}

impl MetaKeyDesc {
    pub const fn new(name: &'static str, ty: ExprTyDesc) -> Self {
        Self { name, ty }
    }
}

/// Operation interface descriptor matching `Interface` in `core/defs/lib.glog`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterfaceDesc {
    Additive,
    Apply,
    BranchGuard,
    BranchTerminator,
    Callable,
    CaseGuard,
    Commutative,
    Congruent,
    ConstantLike,
    CountedLoop,
    ExitScope,
    Gamma,
    Global,
    IntegerArithmetic,
    MemoryRead,
    MemoryWrite,
    NonLocalExit,
    OpCost(i64),
    PromotableAllocation,
    PureInterface,
    ResourceEffects,
    SameOperandAndResultType,
    Speculatable,
    Subtractive,
    Symbol,
    Terminator,
    Theta,
}

/// Complete declarative descriptor for one operation across any dialect.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpDesc {
    pub name: &'static str,
    pub operands: &'static [PortDesc],
    pub results: &'static [TypeDesc],
    pub interfaces: &'static [InterfaceDesc],
}

impl OpDesc {
    pub const fn new(
        name: &'static str,
        operands: &'static [PortDesc],
        results: &'static [TypeDesc],
        interfaces: &'static [InterfaceDesc],
    ) -> Self {
        Self {
            name,
            operands,
            results,
            interfaces,
        }
    }

    /// Extraction cost declared by `InterfaceDesc::OpCost`, defaulting to `1`.
    pub const fn cost(&self) -> u32 {
        let mut i = 0;
        while i < self.interfaces.len() {
            if let InterfaceDesc::OpCost(c) = self.interfaces[i]
                && c >= 0
            {
                return c as u32;
            }
            i += 1;
        }
        1
    }
}
