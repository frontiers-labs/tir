//! Floating-point expressions whose computation type carries the evaluation policy.

use tir_symbolic::term::no_carrier;

use crate::builtin::FloatType;
use crate::ty::{Ctor, Kind, Param, Terms, TypeArg, TypeCtor, TypeSpelling};
use crate::{BlockHandle, Context, TypeId, ValueId, dialect};

#[allow(dead_code, unused_imports)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/fp_ops.rs"));

    pub type FromSIOp = FromSiOp;
    pub type FromSIOpBuilder = FromSiOpBuilder;
    pub type FromUIOp = FromUiOp;
    pub type FromUIOpBuilder = FromUiOpBuilder;
    pub type ToSIOp = ToSiOp;
    pub type ToSIOpBuilder = ToSiOpBuilder;
    pub type ToUIOp = ToUiOp;
    pub type ToUIOpBuilder = ToUiOpBuilder;
}

pub use generated::{
    AddOp, AddOpBuilder, CaptureOp, CaptureOpBuilder, CmpOp, CmpOpBuilder, ConvertOp,
    ConvertOpBuilder, DivOp, DivOpBuilder, FromSIOp, FromSIOpBuilder, FromSiOp, FromUIOp,
    FromUIOpBuilder, FromUiOp, MaterializeOp, MaterializeOpBuilder, MulOp, MulOpBuilder, SubOp,
    SubOpBuilder, ToSIOp, ToSIOpBuilder, ToSiOp, ToUIOp, ToUIOpBuilder, ToUiOp, add, capture, cmp,
    convert, div, from_si, from_ui, materialize, mul, sub, to_si, to_ui,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rounding {
    NearestEven,
    NearestAway,
    TowardZero,
    TowardPositive,
    TowardNegative,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Contraction {
    Separate,
    Permitted,
}

dialect! {
    FpDialect {
        name: "fp",
        operations: [
            CaptureOp, MaterializeOp, AddOp, SubOp, MulOp, DivOp,
            CmpOp, ConvertOp, FromSIOp, FromUIOp, ToSIOp, ToUIOp,
        ],
        types: [ComputationType],
    }
}

static COMPUTATION: Ctor = Ctor::new(TypeCtor {
    dialect: "fp",
    name: "computation",
    params: &[
        ("storage", Param::One(Kind::Data)),
        ("rounding", Param::One(Kind::Sym)),
        ("contraction", Param::One(Kind::Sym)),
    ],
    kind: Kind::Data,
    validate: validate_computation,
    carrier: no_carrier,
});

/// An FP expression indexed by its storage format, rounding and contraction.
pub struct ComputationType;

impl ComputationType {
    #[allow(clippy::new_ret_no_self)]
    pub fn new(
        context: &Context,
        storage: TypeId,
        rounding: Rounding,
        contraction: Contraction,
    ) -> TypeId {
        let terms = context.terms();
        terms
            .intern(
                COMPUTATION.id(terms),
                vec![
                    TypeArg::Type(storage),
                    TypeArg::Sym(terms.name(rounding.name())),
                    TypeArg::Sym(terms.name(contraction.name())),
                ],
            )
            .expect("a binary16, binary32 or binary64 computation type")
    }

    pub fn spelling(terms: &crate::ty::Terms) -> TypeSpelling {
        Ctor::spelling(terms, &COMPUTATION)
    }
}

impl Rounding {
    pub fn name(self) -> &'static str {
        match self {
            Self::NearestEven => "nearest_even",
            Self::NearestAway => "nearest_away",
            Self::TowardZero => "toward_zero",
            Self::TowardPositive => "toward_positive",
            Self::TowardNegative => "toward_negative",
        }
    }
}

impl Contraction {
    pub fn name(self) -> &'static str {
        match self {
            Self::Separate => "separate",
            Self::Permitted => "permitted",
        }
    }
}

fn validate_computation(terms: &Terms, args: &[TypeArg]) -> Result<(), String> {
    let [
        storage @ (TypeArg::Type(_) | TypeArg::Var(_)),
        rounding @ (TypeArg::Sym(_) | TypeArg::Var(_)),
        contraction @ (TypeArg::Sym(_) | TypeArg::Var(_)),
    ] = args
    else {
        return Err(
            "fp.computation requires a storage type, rounding mode and contraction policy".into(),
        );
    };
    if let TypeArg::Type(storage) = storage
        && !is_storage(terms, *storage)
    {
        return Err("fp.computation storage type must be binary16, binary32 or binary64".into());
    }
    if let TypeArg::Sym(rounding) = rounding {
        let rounding = terms.name_text(*rounding);
        if ![
            Rounding::NearestEven,
            Rounding::NearestAway,
            Rounding::TowardZero,
            Rounding::TowardPositive,
            Rounding::TowardNegative,
        ]
        .into_iter()
        .any(|mode| mode.name() == rounding)
        {
            return Err(format!("unknown FP rounding mode '{rounding}'"));
        }
    }
    if let TypeArg::Sym(contraction) = contraction {
        let contraction = terms.name_text(*contraction);
        if ![Contraction::Separate, Contraction::Permitted]
            .into_iter()
            .any(|mode| mode.name() == contraction)
        {
            return Err(format!("unknown FP contraction policy '{contraction}'"));
        }
    }
    Ok(())
}

fn is_storage(terms: &Terms, ty: TypeId) -> bool {
    FloatType::view(terms, ty).is_some_and(|ty| {
        matches!(
            (ty.exp_width(), ty.mant_width()),
            (5, 10) | (8, 23) | (11, 52)
        )
    })
}

/// One arithmetic instruction evaluated at its source rounding boundary.
#[derive(Clone, Copy)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
}

impl BinaryOp {
    pub fn materialize(
        self,
        context: &Context,
        block: &BlockHandle,
        lhs: ValueId,
        rhs: ValueId,
    ) -> ValueId {
        let storage = context.view().get_value(lhs).ty();
        let computation = ComputationType::new(
            context,
            storage,
            Rounding::NearestEven,
            Contraction::Separate,
        );
        let lhs = capture(context)
            .val(lhs)
            .result_type(computation)
            .build(block.end())
            .result();
        let rhs = capture(context)
            .val(rhs)
            .result_type(computation)
            .build(block.end())
            .result();
        let result = match self {
            Self::Add => add(context)
                .val(lhs)
                .val(rhs)
                .result_type(computation)
                .build(block.end())
                .result(),
            Self::Sub => sub(context)
                .val(lhs)
                .val(rhs)
                .result_type(computation)
                .build(block.end())
                .result(),
            Self::Mul => mul(context)
                .val(lhs)
                .val(rhs)
                .result_type(computation)
                .build(block.end())
                .result(),
            Self::Div => div(context)
                .val(lhs)
                .val(rhs)
                .result_type(computation)
                .build(block.end())
                .result(),
        };
        materialize(context)
            .val(result)
            .result_type(storage)
            .build(block.end())
            .result()
    }
}
