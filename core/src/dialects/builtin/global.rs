pub use super::generated::{GlobalOp, GlobalOpBuilder, global};

use crate::expr::{ExprId, ExprView};
use crate::symbol_table::visibility_of;
use crate::{Context, Error, Global, Symbol, TypeId, Visibility};

/// A truncated address difference patched into a global after data layout.
pub struct SymbolDifference {
    pub offset: u64,
    pub symbol: String,
    pub base: String,
    pub width: u64,
}

impl Global for GlobalOp {
    fn address(&self) -> crate::ValueId {
        self.result()
    }

    fn initializer(&self) -> Option<Vec<u8>> {
        self.bytes()
            .or_else(|| self.size().map(|size| vec![0; size as usize]))
    }
}

impl Symbol for GlobalOp {
    fn symbol_name(&self) -> String {
        self.sym_name()
    }

    fn symbol_signature(&self) -> Option<Vec<TypeId>> {
        None
    }

    fn symbol_result_type(&self) -> Option<TypeId> {
        None
    }

    fn symbol_visibility(&self) -> Visibility {
        visibility_of(self)
    }

    fn is_definition(&self) -> bool {
        !self.is_external()
    }
}

crate::register_op_interface!(GlobalOp, Global, Symbol);

impl GlobalOp {
    pub fn sym_name(&self) -> String {
        match self.0.operand_view(0) {
            Some(ExprView::String(sym)) => self.0.context.resolve(sym),
            _ => String::new(),
        }
    }

    pub(crate) fn verify_storage(&self) -> Result<(), Error> {
        self.symbol_differences()?;
        let name = self.sym_name();
        let defines = self.bytes().is_some() as u8 + self.size().is_some() as u8;
        if self.is_external() {
            if defines > 0 || self.align().is_some() {
                return Err(Error::VerificationError(format!(
                    "external global '@{name}' declares storage it does not define"
                )));
            }
            return Ok(());
        }
        if defines != 1 {
            return Err(Error::VerificationError(format!(
                "global '@{name}' must carry either an initializer or a zero-filled size"
            )));
        }
        match self.align() {
            Some(align) if align.is_power_of_two() => Ok(()),
            _ => Err(Error::VerificationError(format!(
                "global '@{name}' must carry a power-of-two alignment"
            ))),
        }
    }

    /// Symbol differences whose operands must resolve in the same object section.
    /// Encoded as metadata list of `builtin.sym_diff(offset, symbol, base, width)` terms.
    pub fn symbol_differences(&self) -> Result<Vec<SymbolDifference>, Error> {
        let invalid = || {
            Error::VerificationError(format!(
                "invalid symbol differences in global '@{}'",
                self.sym_name()
            ))
        };
        let Some(view) = self.0.meta_view("symbol_differences") else {
            return Ok(Vec::new());
        };
        let ExprView::List(entries) = view else {
            return Err(invalid());
        };
        let size = self
            .bytes()
            .map(|bytes| bytes.len() as u64)
            .or_else(|| self.size())
            .ok_or_else(invalid)?;
        let ctx = &self.0.context;
        let ir = ctx.view();
        entries
            .iter()
            .map(|&entry| {
                let ExprView::Term { args, .. } = ir.expr(entry) else {
                    return Err(invalid());
                };
                if args.len() != 4 {
                    return Err(invalid());
                }
                let (
                    ExprView::Int(offset),
                    ExprView::String(symbol),
                    ExprView::String(base),
                    ExprView::Int(width),
                ) = (
                    ir.expr(args[0]),
                    ir.expr(args[1]),
                    ir.expr(args[2]),
                    ir.expr(args[3]),
                )
                else {
                    return Err(invalid());
                };
                let offset = u64::try_from(offset).map_err(|_| invalid())?;
                let width = u64::try_from(width).map_err(|_| invalid())?;
                if !matches!(width, 1 | 2 | 4 | 8)
                    || offset.checked_add(width).is_none_or(|end| end > size)
                {
                    return Err(invalid());
                }
                Ok(SymbolDifference {
                    offset,
                    symbol: ctx.resolve(symbol),
                    base: ctx.resolve(base),
                    width,
                })
            })
            .collect()
    }

    pub fn address(&self) -> crate::ValueId {
        self.result()
    }

    pub fn is_external(&self) -> bool {
        matches!(self.0.meta_view("external"), Some(ExprView::Bool(true)))
    }

    pub fn align(&self) -> Option<u64> {
        match self.0.meta_view("align")? {
            ExprView::Int(align) => u64::try_from(align).ok(),
            _ => None,
        }
    }

    pub fn size(&self) -> Option<u64> {
        match self.0.meta_view("size")? {
            ExprView::Int(size) => u64::try_from(size).ok(),
            _ => None,
        }
    }

    pub fn bytes(&self) -> Option<Vec<u8>> {
        let ExprView::List(bytes) = self.0.meta_view("bytes")? else {
            return None;
        };
        let ir = self.0.context.view();
        bytes
            .iter()
            .map(|&byte| match ir.expr(byte) {
                ExprView::Int(value) => u8::try_from(value).ok(),
                _ => None,
            })
            .collect()
    }

    pub fn section(&self) -> Option<String> {
        match self.0.meta_view("section")? {
            ExprView::String(name) => Some(self.0.context.resolve(name)),
            _ => None,
        }
    }

    /// `(offset, symbol, addend, width)` for each address patched into `bytes`,
    /// stored as metadata list of `builtin.reloc(offset, symbol, addend, width)` terms.
    pub fn relocations(&self) -> Vec<(u64, String, i64, u64)> {
        let Some(ExprView::List(relocations)) = self.0.meta_view("relocations") else {
            return Vec::new();
        };
        let ctx = &self.0.context;
        let ir = ctx.view();
        relocations
            .iter()
            .filter_map(|&reloc| {
                let ExprView::Term { args, .. } = ir.expr(reloc) else {
                    return None;
                };
                if args.len() != 4 {
                    return None;
                }
                let (
                    ExprView::Int(offset),
                    ExprView::String(symbol),
                    ExprView::Int(addend),
                    ExprView::Int(width),
                ) = (
                    ir.expr(args[0]),
                    ir.expr(args[1]),
                    ir.expr(args[2]),
                    ir.expr(args[3]),
                )
                else {
                    return None;
                };
                Some((offset as u64, ctx.resolve(symbol), addend, width as u64))
            })
            .collect()
    }
}

/// A δ definition holding `bytes`, aligned to `align`.
pub fn global_bytes(context: &Context, name: &str, bytes: Vec<u8>, align: u64) -> GlobalOpBuilder {
    let byte_exprs: Box<[ExprId]> = bytes
        .into_iter()
        .map(|b| context.expr(ExprView::Int(i64::from(b))))
        .collect();
    let bytes_list = context.expr(ExprView::List(byte_exprs));
    let align_expr = context.expr(ExprView::Int(align as i64));
    GlobalOpBuilder::new(context)
        .str(name)
        .result_type(crate::ptr::PtrType::opaque(context))
        .meta("bytes", bytes_list)
        .meta("align", align_expr)
}

/// A δ definition reserving `size` zero bytes, aligned to `align`.
pub fn global_zero(context: &Context, name: &str, size: u64, align: u64) -> GlobalOpBuilder {
    let size_expr = context.expr(ExprView::Int(size as i64));
    let align_expr = context.expr(ExprView::Int(align as i64));
    GlobalOpBuilder::new(context)
        .str(name)
        .result_type(crate::ptr::PtrType::opaque(context))
        .meta("size", size_expr)
        .meta("align", align_expr)
}

/// A δ declaration of an object another module defines.
pub fn global_external(context: &Context, name: &str) -> GlobalOpBuilder {
    let ext_expr = context.expr(ExprView::Bool(true));
    GlobalOpBuilder::new(context)
        .str(name)
        .result_type(crate::ptr::PtrType::opaque(context))
        .meta("external", ext_expr)
}
