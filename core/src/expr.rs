//! Open, dialect-extensible typed expressions (`DynExpr`) and key-value metadata (`Meta`).
//!
//! TIR has no attributes. Every operation input is a typed operand holding either
//! an SSA value (`ExprView::Val`) or a typed expression (`Int`, `Bits`, `Bool`,
//! `String`, `Type`, `Block`, `Region`, `Option`, `List`, or an open dialect
//! `Term { name, args }`). Non-semantic or cross-cutting annotations live in
//! typed key-value `MetaEntry` pairs excluded from hash-consing keys.

use tir_adt::{APInt, Sym};

use crate::parse::{Span, text::Parser as IRParser};
use crate::{BlockId, Context, Error, IRFormatter, RegionId, TypeId, ValueId};

/// Handle to a hash-consed `DynExpr` node stored directly in the context's
/// `graphlog_core::Table`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct ExprId(u32);

impl ExprId {
    #[inline]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// Decoded view of one `DynExpr` node.
///
/// Core IR knows only universal atoms plus the open [`ExprView::Term`] form.
/// Dialects represent custom expression values (predicates, physical registers,
/// register assignments, layout specs, target environments, SPIR-V decorations,
/// etc.) as `Term { name: "dialect.ctor", args }` without extending this enum.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExprView {
    Val(ValueId),
    Int(i64),
    Bits(APInt),
    Bool(bool),
    String(Sym),
    Type(TypeId),
    Block(BlockId),
    Region(RegionId),
    Option(Option<ExprId>),
    List(Box<[ExprId]>),
    Term { name: Sym, args: Box<[ExprId]> },
}

/// One typed key-value metadata entry attached to an operation or block.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MetaEntry {
    pub name: Sym,
    pub value: ExprId,
}

impl MetaEntry {
    pub const fn new(name: Sym, value: ExprId) -> Self {
        Self { name, value }
    }
}

/// Optional custom parser for a dialect `Term` expression spelling.
pub type ExprParser =
    for<'src> fn(&str, &mut IRParser<'src>, &Context) -> Result<ExprId, (Span, Error)>;

/// Optional custom printer for a dialect `Term` expression spelling.
pub type ExprPrinter = fn(&Context, &[ExprId], &mut IRFormatter<'_>) -> Result<(), std::fmt::Error>;

/// Custom textual spelling registered for a dialect `Term` constructor.
///
/// Any `Term` without a registered spelling parses and prints generically as
/// `#dialect.ctor(arg0, arg1, ...)`.
#[derive(Clone, Copy)]
pub struct ExprSpelling {
    /// Fully qualified term name (`"layout.spec"`, `"asm.phys_reg"`, etc.).
    pub name: &'static str,
    pub parse: ExprParser,
    pub print: ExprPrinter,
}

impl ExprView {
    /// Prints this expression in TIR textual syntax.
    pub fn print(
        &self,
        context: &Context,
        fmt: &mut IRFormatter<'_>,
    ) -> Result<(), std::fmt::Error> {
        match self {
            ExprView::Val(v) => write!(fmt, "%{}", v.number()),
            ExprView::Int(i) => write!(fmt, "{i}"),
            ExprView::Bits(bits) => write!(fmt, "{bits}"),
            ExprView::Bool(b) => fmt.write(if *b { "true" } else { "false" }),
            ExprView::String(sym) => {
                let s = context.resolve(*sym);
                write!(fmt, "{s:?}")
            }
            ExprView::Type(ty) => context.registry().print_type(*ty, fmt),
            ExprView::Block(b) => write!(fmt, "^bb{}", fmt.region_block_number(*b)),
            ExprView::Region(r) => {
                crate::region_format::print_inline_region(fmt, context, &context.get_region(*r))
            }
            ExprView::Option(None) => fmt.write("none"),
            ExprView::Option(Some(inner)) => {
                fmt.write("some(")?;
                context
                    .view()
                    .with_expr(*inner, |v| v.print(context, fmt))?;
                fmt.write(")")
            }
            ExprView::List(items) => {
                fmt.write("[")?;
                for (i, &item) in items.iter().enumerate() {
                    if i > 0 {
                        fmt.write(", ")?;
                    }
                    context.view().with_expr(item, |v| v.print(context, fmt))?;
                }
                fmt.write("]")
            }
            ExprView::Term { name, args } => {
                let full_name = context.resolve(*name);
                if let Some(printer) = context.registry().expr_printer(&full_name) {
                    return printer(context, args, fmt);
                }
                write!(fmt, "#{full_name}")?;
                if !args.is_empty() {
                    fmt.write("(")?;
                    for (i, &arg) in args.iter().enumerate() {
                        if i > 0 {
                            fmt.write(", ")?;
                        }
                        context.view().with_expr(arg, |v| v.print(context, fmt))?;
                    }
                    fmt.write(")")?;
                }
                Ok(())
            }
        }
    }
}
