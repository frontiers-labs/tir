#[allow(dead_code, unused_imports)]
pub(crate) mod generated {
    include!(concat!(env!("OUT_DIR"), "/builtin_ops.rs"));

    pub type AddIOp = AddiOp;
    pub type AddIOpBuilder = AddiOpBuilder;
    pub type SubIOp = SubiOp;
    pub type SubIOpBuilder = SubiOpBuilder;
    pub type MulIOp = MuliOp;
    pub type MulIOpBuilder = MuliOpBuilder;
    pub type DivSIOp = DivsiOp;
    pub type DivSIOpBuilder = DivsiOpBuilder;
    pub type DivUIOp = DivuiOp;
    pub type DivUIOpBuilder = DivuiOpBuilder;
    pub type RemSIOp = RemsiOp;
    pub type RemSIOpBuilder = RemsiOpBuilder;
    pub type RemUIOp = RemuiOp;
    pub type RemUIOpBuilder = RemuiOpBuilder;
    pub type AndIOp = AndiOp;
    pub type AndIOpBuilder = AndiOpBuilder;
    pub type OrIOp = OriOp;
    pub type OrIOpBuilder = OriOpBuilder;
    pub type XOrIOp = XoriOp;
    pub type XOrIOpBuilder = XoriOpBuilder;
    pub type ShlIOp = ShliOp;
    pub type ShlIOpBuilder = ShliOpBuilder;
    pub type ShrUIOp = ShruiOp;
    pub type ShrUIOpBuilder = ShruiOpBuilder;
    pub type ShrSIOp = ShrsiOp;
    pub type ShrSIOpBuilder = ShrsiOpBuilder;
    pub type CmpIOp = CmpiOp;
    pub type CmpIOpBuilder = CmpiOpBuilder;
    pub type ExtSIOp = ExtsiOp;
    pub type ExtSIOpBuilder = ExtsiOpBuilder;
    pub type ExtUIOp = ExtuiOp;
    pub type ExtUIOpBuilder = ExtuiOpBuilder;
    pub type TruncIOp = TrunciOp;
    pub type TruncIOpBuilder = TrunciOpBuilder;

    impl ModuleOp {
        pub fn body(&self) -> crate::BlockHandle {
            let region = self.0.regions()[0];
            let entry = self.0.context.get_region(region).entry_block();
            self.0.context.get_block(entry)
        }
    }

    impl crate::Terminator for ModuleEndOp {}
    crate::register_op_interface!(ModuleEndOp, crate::Terminator);

    impl crate::Pure for FnToPtrOp {}
    impl crate::Speculatable for FnToPtrOp {}
    crate::register_op_interface!(FnToPtrOp, crate::Pure, crate::Speculatable);

    impl crate::Pure for PtrToFnOp {}
    impl crate::Speculatable for PtrToFnOp {}
    crate::register_op_interface!(PtrToFnOp, crate::Pure, crate::Speculatable);

    impl crate::Speculatable for FreezeOp {}
    crate::register_op_interface!(FreezeOp, crate::Speculatable);

    impl crate::Congruent for RefineOp {}
    crate::register_op_interface!(RefineOp, crate::Congruent);

    impl crate::Speculatable for ConstantOp {}
    crate::register_op_interface!(ConstantOp, crate::ConstantLike, crate::Speculatable);

    impl crate::Additive for AddiOp {}
    impl crate::Commutative for AddiOp {}
    impl crate::SameOperandAndResultType for AddiOp {}
    impl crate::IntegerArithmetic for AddiOp {}
    impl crate::Speculatable for AddiOp {}
    crate::register_op_interface!(
        AddiOp,
        crate::Additive,
        crate::Commutative,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::Speculatable
    );

    impl crate::Subtractive for SubiOp {}
    impl crate::SameOperandAndResultType for SubiOp {}
    impl crate::IntegerArithmetic for SubiOp {}
    impl crate::Speculatable for SubiOp {}
    crate::register_op_interface!(
        SubiOp,
        crate::Subtractive,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::Speculatable
    );

    impl crate::Commutative for MuliOp {}
    impl crate::SameOperandAndResultType for MuliOp {}
    impl crate::IntegerArithmetic for MuliOp {}
    impl crate::Speculatable for MuliOp {}
    impl crate::OpCost for MuliOp {
        fn cost(&self) -> u32 {
            4
        }
    }
    crate::register_op_interface!(
        MuliOp,
        crate::Commutative,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::Speculatable,
        crate::OpCost
    );

    impl crate::SameOperandAndResultType for DivsiOp {}
    impl crate::IntegerArithmetic for DivsiOp {}
    impl crate::OpCost for DivsiOp {
        fn cost(&self) -> u32 {
            16
        }
    }
    crate::register_op_interface!(
        DivsiOp,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::OpCost
    );

    impl crate::SameOperandAndResultType for DivuiOp {}
    impl crate::IntegerArithmetic for DivuiOp {}
    impl crate::OpCost for DivuiOp {
        fn cost(&self) -> u32 {
            16
        }
    }
    crate::register_op_interface!(
        DivuiOp,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::OpCost
    );

    impl crate::SameOperandAndResultType for RemsiOp {}
    impl crate::IntegerArithmetic for RemsiOp {}
    impl crate::OpCost for RemsiOp {
        fn cost(&self) -> u32 {
            16
        }
    }
    crate::register_op_interface!(
        RemsiOp,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::OpCost
    );

    impl crate::SameOperandAndResultType for RemuiOp {}
    impl crate::IntegerArithmetic for RemuiOp {}
    impl crate::OpCost for RemuiOp {
        fn cost(&self) -> u32 {
            16
        }
    }
    crate::register_op_interface!(
        RemuiOp,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::OpCost
    );

    impl crate::Commutative for AndiOp {}
    impl crate::SameOperandAndResultType for AndiOp {}
    impl crate::IntegerArithmetic for AndiOp {}
    impl crate::Speculatable for AndiOp {}
    crate::register_op_interface!(
        AndiOp,
        crate::Commutative,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::Speculatable
    );

    impl crate::Commutative for OriOp {}
    impl crate::SameOperandAndResultType for OriOp {}
    impl crate::IntegerArithmetic for OriOp {}
    impl crate::Speculatable for OriOp {}
    crate::register_op_interface!(
        OriOp,
        crate::Commutative,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::Speculatable
    );

    impl crate::Commutative for XoriOp {}
    impl crate::SameOperandAndResultType for XoriOp {}
    impl crate::IntegerArithmetic for XoriOp {}
    impl crate::Speculatable for XoriOp {}
    crate::register_op_interface!(
        XoriOp,
        crate::Commutative,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::Speculatable
    );

    impl crate::SameOperandAndResultType for ShliOp {}
    impl crate::IntegerArithmetic for ShliOp {}
    impl crate::Speculatable for ShliOp {}
    crate::register_op_interface!(
        ShliOp,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::Speculatable
    );

    impl crate::SameOperandAndResultType for ShruiOp {}
    impl crate::IntegerArithmetic for ShruiOp {}
    impl crate::Speculatable for ShruiOp {}
    crate::register_op_interface!(
        ShruiOp,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::Speculatable
    );

    impl crate::SameOperandAndResultType for ShrsiOp {}
    impl crate::IntegerArithmetic for ShrsiOp {}
    impl crate::Speculatable for ShrsiOp {}
    crate::register_op_interface!(
        ShrsiOp,
        crate::SameOperandAndResultType,
        crate::IntegerArithmetic,
        crate::Speculatable
    );

    impl crate::Speculatable for ExtsiOp {}
    crate::register_op_interface!(ExtsiOp, crate::Speculatable);
    impl crate::Speculatable for ExtuiOp {}
    crate::register_op_interface!(ExtuiOp, crate::Speculatable);
    impl crate::Speculatable for TrunciOp {}
    crate::register_op_interface!(TrunciOp, crate::Speculatable);
    impl crate::Speculatable for BitcastOp {}
    crate::register_op_interface!(BitcastOp, crate::Speculatable);
    impl crate::Speculatable for CmpiOp {}
    crate::register_op_interface!(CmpiOp, crate::Speculatable);
}

mod arith;
mod fn_type;
mod global;
mod state;
mod tuple;
mod type_def;
pub mod ub;

use tir_symbolic::term::{ctor, no_carrier, valid};

use crate::ty::{Ctor, Kind, Terms, TypeArg, TypeCtor, TypeSpelling};
use crate::{Context, Error, TypeId, dialect};

use crate as tir;

pub use crate::interfaces::{
    Additive, Commutative, Congruent, ConstantLike, IntegerArithmetic, OpCost,
    Pure as PureInterface, SameOperandAndResultType, Speculatable, Subtractive, Symbol, Terminator,
    Visibility,
};
pub use arith::*;
pub use fn_type::*;
pub use generated::{
    AddiOp, AndiOp, CmpiOp, DivsiOp, DivuiOp, ExtsiOp, ExtuiOp, ModuleEndOp, ModuleEndOpBuilder,
    ModuleOp, ModuleOpBuilder, MuliOp, OriOp, RemsiOp, RemuiOp, ShliOp, ShrsiOp, ShruiOp, SubiOp,
    TrunciOp, XoriOp, module, module_end,
};
pub use global::*;
pub use state::*;
pub use tuple::*;
pub use type_def::*;
pub use ub::*;

pub mod ops {
    pub use super::arith::*;
    pub use super::fn_type::*;
    pub use super::generated::{
        ModuleEndOp, ModuleEndOpBuilder, ModuleOp, ModuleOpBuilder, module, module_end,
    };
    pub use super::global::*;
    pub use super::tuple::*;
    pub use super::type_def::{TypeDefOp, type_def};
    pub use super::ub::*;
}

dialect! {
    BuiltinDialect {
        name: "builtin",
        operations: [
            ModuleOp,
            ModuleEndOp,
            ConstantOp,
            AddIOp,
            SubIOp,
            MulIOp,
            DivSIOp,
            DivUIOp,
            RemSIOp,
            RemUIOp,
            AndIOp,
            OrIOp,
            XOrIOp,
            ShlIOp,
            ShrUIOp,
            ShrSIOp,
            CmpIOp,
            ExtSIOp,
            ExtUIOp,
            TruncIOp,
            BitcastOp,
            MakeTupleOp,
            TupleGetOp,
            GlobalOp,
            FnToPtrOp,
            PtrToFnOp,
            AssumeOp,
            FreezeOp,
            RefineOp,
        ],
        types: [
            IntegerType, FloatType, IndexType, UnitType, TupleType, FnType, VarArgsType, StateType,
            NamedType, AggregateType(AggregateKind::Struct), AggregateType(AggregateKind::Union),
            AggregateType(AggregateKind::Variant),
        ],
    }
}

/// `builtin.i<W>`, written `!iW`: a bit vector of `W` bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntegerType {
    width: u64,
}

impl IntegerType {
    #[allow(clippy::new_ret_no_self)]
    pub fn new(context: &Context, width: u64) -> TypeId {
        context.terms().int(width)
    }

    pub fn view(terms: &impl AsRef<Terms>, ty: TypeId) -> Option<Self> {
        let width = terms.as_ref().int_width(ty)?;
        Some(Self { width })
    }

    pub fn width(&self) -> u64 {
        self.width
    }

    pub fn spelling(_terms: &Terms) -> TypeSpelling {
        TypeSpelling {
            ctor: ctor::INT,
            keys: &["i"],
            parse: |mnemonic, parser, context| {
                use tir::parse::common::Cursor;
                mnemonic
                    .strip_prefix('i')
                    .and_then(|rest| rest.parse::<u64>().ok())
                    .map(|width| Self::new(context, width))
                    .ok_or((parser.span(), Error::ExpectedType))
            },
            print: |spellings, ty, fmt| match Self::view(spellings, ty) {
                Some(int) => fmt.write(format!("i{}", int.width)),
                None => spellings.print_generic(ty, fmt),
            },
            variadic_tail: false,
        }
    }
}

/// A binary floating-point type described by its exponent and mantissa widths
/// (the mantissa excludes the implicit leading bit), matching
/// [`tir_adt::APFloat`]. The named formats are the IEEE 754 binary8-binary64
/// interchange formats (with both OCP FP8 encodings) plus bfloat16; any of them
/// is a valid operand of the shared `*f` arithmetic ops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FloatType {
    exp_width: u32,
    mant_width: u32,
}

/// `(exp_width, mant_width, mnemonic)` for each named format.
const FLOAT_FORMATS: [(u32, u32, &str); 6] = [
    (4, 3, "f8e4m3"),
    (5, 2, "f8e5m2"),
    (5, 10, "f16"),
    (8, 7, "bf16"),
    (8, 23, "f32"),
    (11, 52, "f64"),
];

impl FloatType {
    #[allow(clippy::new_ret_no_self)]
    pub fn new(context: &Context, exp_width: u32, mant_width: u32) -> TypeId {
        let args = vec![
            TypeArg::Nat(u64::from(exp_width)),
            TypeArg::Nat(u64::from(mant_width)),
        ];
        context
            .terms()
            .intern(ctor::FLOAT, args)
            .expect("a float type")
    }

    pub fn f8e4m3(context: &Context) -> TypeId {
        Self::new(context, 4, 3)
    }

    pub fn f8e5m2(context: &Context) -> TypeId {
        Self::new(context, 5, 2)
    }

    pub fn f16(context: &Context) -> TypeId {
        Self::new(context, 5, 10)
    }

    pub fn bf16(context: &Context) -> TypeId {
        Self::new(context, 8, 7)
    }

    pub fn f32(context: &Context) -> TypeId {
        Self::new(context, 8, 23)
    }

    pub fn f64(context: &Context) -> TypeId {
        Self::new(context, 11, 52)
    }

    /// The format a mnemonic (`f32`, `bf16`) names.
    pub fn named(context: &Context, mnemonic: &str) -> Option<TypeId> {
        let (exponent, mantissa, _) = FLOAT_FORMATS
            .iter()
            .find(|(_, _, name)| *name == mnemonic)?;
        Some(
            context
                .terms()
                .float(u64::from(*exponent), u64::from(*mantissa)),
        )
    }

    pub fn view(terms: &impl AsRef<Terms>, ty: TypeId) -> Option<Self> {
        let terms = terms.as_ref();
        if terms.ctor(ty) != ctor::FLOAT {
            return None;
        }
        Some(Self {
            exp_width: u32::try_from(terms.nat(ty, 0)?).ok()?,
            mant_width: u32::try_from(terms.nat(ty, 1)?).ok()?,
        })
    }

    pub fn exp_width(&self) -> u32 {
        self.exp_width
    }

    pub fn mant_width(&self) -> u32 {
        self.mant_width
    }

    /// Total storage width, including the sign bit.
    pub fn bit_width(&self) -> u32 {
        1 + self.exp_width + self.mant_width
    }

    pub fn spelling(_terms: &Terms) -> TypeSpelling {
        TypeSpelling {
            ctor: ctor::FLOAT,
            keys: &["f", "bf"],
            parse: |mnemonic, parser, context| {
                use tir::parse::common::Cursor;
                // A format with no name of its own prints as `builtin.f<E, M>`.
                if mnemonic == "f" {
                    return crate::ty::parse_generic(ctor::FLOAT, parser, context);
                }
                FLOAT_FORMATS
                    .iter()
                    .find(|(_, _, name)| *name == mnemonic)
                    .map(|&(exp, mant, _)| Self::new(context, exp, mant))
                    .ok_or((parser.span(), Error::ExpectedType))
            },
            print: |spellings, ty, fmt| {
                let named = Self::view(spellings, ty).and_then(|float| {
                    FLOAT_FORMATS
                        .iter()
                        .find(|&&(exp, mant, _)| exp == float.exp_width && mant == float.mant_width)
                });
                match named {
                    Some((_, _, name)) => fmt.write(name),
                    None => spellings.print_generic(ty, fmt),
                }
            },
            variadic_tail: false,
        }
    }
}

static INDEX: Ctor = Ctor::new(TypeCtor {
    dialect: "builtin",
    name: "index",
    params: &[],
    kind: Kind::Data,
    validate: valid,
    carrier: no_carrier,
});

/// `builtin.index`: an address-sized count whose width the target picks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndexType;

impl IndexType {
    #[allow(clippy::new_ret_no_self)]
    pub fn new(context: &Context) -> TypeId {
        let terms = context.terms();
        terms
            .intern(INDEX.id(terms), vec![])
            .expect("the index type")
    }

    pub fn view(terms: &impl AsRef<Terms>, ty: TypeId) -> Option<Self> {
        let terms = terms.as_ref();
        INDEX.is(terms, ty).then_some(Self)
    }

    pub fn spelling(terms: &Terms) -> TypeSpelling {
        TypeSpelling {
            ctor: INDEX.id(terms),
            keys: &["index"],
            parse: |_, _, context| Ok(Self::new(context)),
            print: |_, _, fmt| fmt.write("index"),
            variadic_tail: false,
        }
    }
}

/// `builtin.unit`: the type with one value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnitType;

impl UnitType {
    #[allow(clippy::new_ret_no_self)]
    pub fn new(context: &Context) -> TypeId {
        context
            .terms()
            .intern(ctor::UNIT, vec![])
            .expect("the unit type")
    }

    pub fn view(terms: &impl AsRef<Terms>, ty: TypeId) -> Option<Self> {
        (terms.as_ref().ctor(ty) == ctor::UNIT).then_some(Self)
    }

    pub fn spelling(_terms: &Terms) -> TypeSpelling {
        TypeSpelling {
            ctor: ctor::UNIT,
            keys: &["unit"],
            parse: |_, _, context| Ok(Self::new(context)),
            print: |_, _, fmt| fmt.write("unit"),
            variadic_tail: false,
        }
    }
}
