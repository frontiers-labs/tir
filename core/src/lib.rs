extern crate self as tir;

pub use graphlog_core;
pub use linkme;

/// Declares an entity's identity from the context-wide allocator.
macro_rules! id_newtype {
    ($name:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(transparent)]
        pub struct $name(u32);

        impl $name {
            pub(crate) fn new(id: u32) -> Self {
                Self(id)
            }

            pub fn number(self) -> u32 {
                self.0
            }

            pub fn from_number(id: u32) -> Self {
                Self(id)
            }

            pub(crate) fn raw(self) -> u32 {
                self.0
            }
        }
    };
}

#[allow(dead_code)]
mod core_meta {
    include!(concat!(env!("OUT_DIR"), "/core_meta.rs"));
}

pub mod analysis;
pub mod backend;
pub(crate) mod backend_commit;
pub mod binding;
mod block;
mod builder;
mod context;
pub mod db;
mod dialect;
pub mod dialects;
mod error;
pub mod expr;
pub mod interfaces;
#[cfg(feature = "interp")]
pub mod interp;
pub mod ir_formatter;
pub mod ir_schema;
pub mod layout;
pub mod memstats;
mod operand;
pub mod operation;
mod pass;
pub mod passes;
mod print;
mod region;
pub mod region_format;
pub mod registry;
mod rvsdg_commit;
pub mod schema;
pub mod sem;
pub mod state_verification;
pub mod symbol_table;
mod target_env;
mod ty;
mod typecheck;
pub mod utils;
mod value;
mod view;
mod vm_exec;

pub use tir_macros::{define_op_desc, dialect};

pub mod helpers {
    pub use tir_macros::{define_op_desc, dialect};
}
pub mod parse;

pub use block::{BlockHandle, BlockId};
pub use builder::IrBuilder;
pub use context::Context;
pub use dialect::{Dialect, OperationParser};
pub use error::Error;
pub use expr::{ExprId, ExprParser, ExprPrinter, ExprSpelling, ExprView, MetaEntry};
pub use interfaces::{
    Additive, Apply, Binding, BranchGuard, BranchTerminator, Callable, CaseGuard, Commutative,
    Congruent, ConstantLike, CountedLoop, ExitScope, ExitScopeKind, ExitTarget, Gamma, Global,
    IntegerArithmetic, MemoryRead, MemoryWrite, NonLocalExit, OpCost, PromotableAllocation, Pure,
    ResourceAccess, ResourceEffect, ResourceEffects, SameOperandAndResultType, Speculatable,
    Subtractive, Symbol, Terminator, Theta, Visibility,
};
pub use ir_formatter::IRFormatter;
pub use layout::{DataLayout, Endianness, LAYOUT_SPEC, data_layout_spec};
pub use operand::Operand;
pub use operation::{
    DialectName, ExprIds, ImplementsOpInterface, InsertionPoint, NativeDeclaration, NativeIdentity,
    NewOp, OpBuilder, OpHandle, OpId, Operation, OperationName, RegionIds, ValueIds,
};
pub use pass::{
    CompiledPass, PASSES, Pass, PassError, PassInfo, PassManager, PassTarget, parse_pipeline,
    registered_passes, report_pass_timing,
};
pub use print::print_ir;
pub use region::{RegionHandle, RegionId, RegionKind};
pub use registry::Registry;
pub use schema::{META_KEYS, OP_SCHEMAS, OpSchema, build_type, schema_json, type_schema_json};
pub use state_verification::verify_state_forks;
pub use symbol_table::{SymbolEntry, SymbolTable};
pub use target_env::{TARGET_ENV, TargetEnv, target_env_spec};
pub use tir_adt::{Dag, NodeId, Sym};
pub use ty::{
    Ctor, CtorId, Kind, Name, Param, Spellings, Terms, TypeArg, TypeCtor, TypeId, TypeParser,
    TypePrinter, TypeSpelling, TypeTerm,
};
pub use typecheck::{
    ObligationSite, OperandIndex, ResultIndex, TypeCheckError, TypeDiagnostic, TypeFailure,
    check_types,
};
pub use value::{Use, Value, ValueId};
pub use view::IrView;

pub use dialects::builtin;
pub use dialects::cfg;
pub use dialects::fp;
pub use dialects::func;
pub use dialects::ptr;
pub use dialects::scf;
pub use dialects::state;
pub use dialects::vector;
