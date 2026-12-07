pub use super::generated::{
    AddIOp, AddIOpBuilder, AndIOp, AndIOpBuilder, BitcastOp, BitcastOpBuilder, CmpIOp,
    CmpIOpBuilder, ConstantOp, ConstantOpBuilder, DivSIOp, DivSIOpBuilder, DivUIOp, DivUIOpBuilder,
    ExtSIOp, ExtSIOpBuilder, ExtUIOp, ExtUIOpBuilder, MulIOp, MulIOpBuilder, OrIOp, OrIOpBuilder,
    RemSIOp, RemSIOpBuilder, RemUIOp, RemUIOpBuilder, ShlIOp, ShlIOpBuilder, ShrSIOp,
    ShrSIOpBuilder, ShrUIOp, ShrUIOpBuilder, SubIOp, SubIOpBuilder, TruncIOp, TruncIOpBuilder,
    XOrIOp, XOrIOpBuilder, addi, andi, bitcast, cmpi, constant, divsi, divui, extsi, extui, muli,
    ori, remsi, remui, shli, shrsi, shrui, subi, trunci, xori,
};

use crate as tir;
use crate::Context;
use crate::expr::ExprView;

impl crate::ConstantLike for ConstantOp {
    fn constant_value(&self) -> tir::utils::APInt {
        let context = self.0.context.clone();
        let ty = context.view().get_value(self.result()).ty();
        let width = crate::builtin::IntegerType::view(&context, ty).map_or(64, |int| int.width());
        match self.0.operand_view(0) {
            Some(ExprView::Bits(bits)) => bits,
            Some(ExprView::Int(v)) => tir::utils::APInt::new(width, v as u64).with_signed(true),
            _ => tir::utils::APInt::zero(width).with_signed(true),
        }
    }
}

/// Comparison predicate shared by `builtin.cmpi`, `ptr.cmp`, and `fp.cmp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Predicate {
    Eq,
    Ne,
    Slt,
    Sle,
    Sgt,
    Sge,
    Ult,
    Ule,
    Ugt,
    Uge,
    Oeq,
    One,
    Olt,
    Ole,
    Ogt,
    Oge,
    Ord,
    Ueq,
    Une,
    Uno,
}

impl Predicate {
    pub const INTEGER: &'static [Self] = &[
        Self::Eq,
        Self::Ne,
        Self::Slt,
        Self::Sle,
        Self::Sgt,
        Self::Sge,
        Self::Ult,
        Self::Ule,
        Self::Ugt,
        Self::Uge,
    ];

    pub const FLOAT: &'static [Self] = &[
        Self::Oeq,
        Self::One,
        Self::Olt,
        Self::Ole,
        Self::Ogt,
        Self::Oge,
        Self::Ord,
        Self::Ueq,
        Self::Une,
        Self::Uno,
    ];

    pub fn parse(s: &str) -> Option<Self> {
        Self::INTEGER
            .iter()
            .chain(Self::FLOAT.iter())
            .copied()
            .find(|p| p.as_str() == s)
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Eq => "eq",
            Self::Ne => "ne",
            Self::Slt => "slt",
            Self::Sle => "sle",
            Self::Sgt => "sgt",
            Self::Sge => "sge",
            Self::Ult => "ult",
            Self::Ule => "ule",
            Self::Ugt => "ugt",
            Self::Uge => "uge",
            Self::Oeq => "oeq",
            Self::One => "one",
            Self::Olt => "olt",
            Self::Ole => "ole",
            Self::Ogt => "ogt",
            Self::Oge => "oge",
            Self::Ord => "ord",
            Self::Ueq => "ueq",
            Self::Une => "une",
            Self::Uno => "uno",
        }
    }

    pub fn to_expr(self, context: &Context, term: &str) -> crate::ExprId {
        let ctor = context.intern(term);
        let name = context.intern(self.as_str());
        let arg = context.expr(ExprView::String(name));
        context.expr(ExprView::Term {
            name: ctor,
            args: Box::new([arg]),
        })
    }
}

/// A `builtin.constant` of `ty` holding `value`.
pub fn literal(context: &Context, value: &tir::utils::APInt, ty: tir::TypeId) -> ConstantOpBuilder {
    ConstantOpBuilder::new(context)
        .bits(value.clone())
        .result_type(ty)
}
