use tir::{CompiledPass, Context, ExprId, NativeIdentity, OpId, Pass, PassError};

use crate::backend::PhysReg;
use crate::backend::regalloc::{RegClassId, RegClassInfo};
use crate::backend::registers::{RegClassType, phys_expr};

/// Structured value domain seeded into `core::isel::src_domain`.
/// Discriminants match `core/defs/isel.glog::ValueDomain` in declaration order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum ValueDomain {
    Int = 0,
    Float = 1,
    Ptr = 2,
    FixedVecInt = 3,
    FixedVecFloat = 4,
    ScalableVecInt = 5,
    ScalableVecFloat = 6,
}

/// Comparison predicate seeded into `core::isel::src_pred`.
/// Discriminants match `core/defs/isel.glog::CmpPred` in declaration order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum CmpPred {
    Eq = 0,
    Ne = 1,
    Slt = 2,
    Sle = 3,
    Sgt = 4,
    Sge = 5,
    Ult = 6,
    Ule = 7,
    Ugt = 8,
    Uge = 9,
    Oeq = 10,
    Une = 11,
    Olt = 12,
    Ole = 13,
    Ogt = 14,
    Oge = 15,
}

impl CmpPred {
    pub fn from_predicate(pred: crate::builtin::Predicate) -> Option<Self> {
        use crate::builtin::Predicate as P;
        match pred {
            P::Eq => Some(Self::Eq),
            P::Ne => Some(Self::Ne),
            P::Slt => Some(Self::Slt),
            P::Sle => Some(Self::Sle),
            P::Sgt => Some(Self::Sgt),
            P::Sge => Some(Self::Sge),
            P::Ult => Some(Self::Ult),
            P::Ule => Some(Self::Ule),
            P::Ugt => Some(Self::Ugt),
            P::Uge => Some(Self::Uge),
            P::Oeq => Some(Self::Oeq),
            P::Une => Some(Self::Une),
            P::Olt => Some(Self::Olt),
            P::Ole => Some(Self::Ole),
            P::Ogt => Some(Self::Ogt),
            P::Oge => Some(Self::Oge),
            P::Ord | P::Ueq | P::Uno | P::One => None,
        }
    }
}

/// Floating-point rounding mode seeded into `core::isel::src_rm`.
/// Discriminants match `core/defs/isel.glog::RoundMode` in declaration order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum RoundMode {
    NearestEven = 0,
    TowardZero = 1,
    TowardNegative = 2,
    TowardPositive = 3,
    NearestAway = 4,
}

impl RoundMode {
    pub fn from_rounding(rm: crate::fp::Rounding) -> Self {
        use crate::fp::Rounding as R;
        match rm {
            R::NearestEven => Self::NearestEven,
            R::TowardZero => Self::TowardZero,
            R::TowardNegative => Self::TowardNegative,
            R::TowardPositive => Self::TowardPositive,
            R::NearestAway => Self::NearestAway,
        }
    }

    pub fn from_symbol(sym: &str) -> Option<Self> {
        match sym {
            "nearest_even" => Some(Self::NearestEven),
            "toward_zero" => Some(Self::TowardZero),
            "toward_negative" => Some(Self::TowardNegative),
            "toward_positive" => Some(Self::TowardPositive),
            "nearest_away" => Some(Self::NearestAway),
            _ => None,
        }
    }
}

/// Immediate encoding range check descriptor generated from TMDL operand specs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImmFmt {
    pub bits: u8,
    pub signed: bool,
    pub scale: u64,
    pub negate: bool,
}

impl ImmFmt {
    pub fn fits(self, imm: i64) -> bool {
        let val = if self.negate {
            let Some(n) = imm.checked_neg() else {
                return false;
            };
            n
        } else {
            imm
        };
        let scale = self.scale as i64;
        if scale <= 0 || val % scale != 0 {
            return false;
        }
        let scaled = val / scale;
        if self.bits == 0 {
            return scaled == 0;
        }
        if self.signed {
            if self.bits >= 64 {
                return true;
            }
            let lo = -(1i64 << (self.bits - 1));
            let hi = (1i64 << (self.bits - 1)) - 1;
            scaled >= lo && scaled <= hi
        } else {
            if scaled < 0 {
                return false;
            }
            if self.bits >= 63 {
                return true;
            }
            let hi = (1i64 << self.bits) - 1;
            scaled <= hi
        }
    }
}

/// Strongly-typed target lowering action produced by each synthesized ISel rule.
/// Every instruction identity is a compile-time `fn() -> NativeIdentity` and
/// every register class / physical register is a typed `RegClassId` / `PhysReg`.
#[derive(Clone, Copy)]
pub enum IselAction {
    Single {
        target_op: fn() -> NativeIdentity,
        res_class: Option<RegClassId>,
        swap: bool,
        mask_narrow_const: bool,
        vec_demands_max_bits: Option<u32>,
    },
    ConstZeroPin {
        target_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        pin: PhysReg,
        mask_narrow_const: bool,
    },
    ImmFold {
        target_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        const_arg: u8,
        negate: bool,
    },
    DispFold {
        target_op: fn() -> NativeIdentity,
        res_class: Option<RegClassId>,
        ptr_arg: u8,
    },
    Jmp {
        target_op: fn() -> NativeIdentity,
        pin: Option<PhysReg>,
    },
    Branch {
        target_op: fn() -> NativeIdentity,
        swap: bool,
    },
    CmpBr {
        def_op: fn() -> NativeIdentity,
        br_op: fn() -> NativeIdentity,
        swap: bool,
    },
    BareTestBr {
        def_op: fn() -> NativeIdentity,
        br_op: fn() -> NativeIdentity,
    },
    BareMaskBr {
        mask_op: fn() -> NativeIdentity,
        mask_class: RegClassId,
        br_op: fn() -> NativeIdentity,
        pin: Option<PhysReg>,
    },
    BareRegMaskBr {
        const_op: fn() -> NativeIdentity,
        const_class: RegClassId,
        and_op: fn() -> NativeIdentity,
        and_class: RegClassId,
        br_op: fn() -> NativeIdentity,
    },
    CmpSet {
        def_op: fn() -> NativeIdentity,
        set_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        swap: bool,
    },
    ZExt1 {
        mask_op: fn() -> NativeIdentity,
        mask_class: RegClassId,
        ext_op: fn() -> NativeIdentity,
        res_class: RegClassId,
    },
    FCmpXor1 {
        feq_op: fn() -> NativeIdentity,
        feq_class: RegClassId,
        xor_op: fn() -> NativeIdentity,
        res_class: RegClassId,
    },
    FpOeqPair {
        def_op: fn() -> NativeIdentity,
        set_op: fn() -> NativeIdentity,
        set_class: RegClassId,
        and_op: fn() -> NativeIdentity,
        res_class: RegClassId,
    },
    FixedPair {
        ext_op: fn() -> NativeIdentity,
        div_op: fn() -> NativeIdentity,
        res_class: RegClassId,
    },
    RemMsub {
        div_op: fn() -> NativeIdentity,
        msub_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        rn: u8,
        rm: u8,
        ra: u8,
    },
    SExt32Cmp {
        shl_op: fn() -> NativeIdentity,
        shr_op: fn() -> NativeIdentity,
        cmp_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        swap: bool,
    },
    NeSubSltu {
        zero_op: fn() -> NativeIdentity,
        zero_pin: PhysReg,
        sub_op: fn() -> NativeIdentity,
        sltu_op: fn() -> NativeIdentity,
        res_class: RegClassId,
    },
}

/// Complete compiled ISel package emitted per backend target.
#[derive(Clone, Copy)]
pub struct IselTable {
    pub bitcode: &'static [u8],
    pub extern_kinds: fn() -> Vec<NativeIdentity>,
    pub actions: &'static [IselAction],
    pub imm_fmts: &'static [ImmFmt],
    pub features: &'static [&'static str],
}

/// Synthesized Graphlog instruction selection pass.
///
/// Configured per-target with the compiled `GLOG` v1 bitcode, typed action
/// tables, active subtarget features, interned register-class `TypeId`s, and
/// physical register expressions.
#[derive(Default)]
pub struct InstructionSelectPass {
    table: Option<&'static IselTable>,
    features: Vec<&'static str>,
    reg_classes: Vec<(&'static str, u32)>,
    class_ids: Vec<RegClassId>,
    phys_regs: Vec<(&'static str, u16, ExprId)>,
}

impl InstructionSelectPass {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn for_target(
        context: &Context,
        table: &'static IselTable,
        features: Vec<&'static str>,
        classes: &'static [RegClassInfo],
        hardwired_zeros: &'static [(&'static str, u16)],
    ) -> Self {
        let reg_classes = classes
            .iter()
            .map(|class| {
                let id = RegClassId::new(class);
                (class.name, RegClassType::new(context, id).number())
            })
            .collect();
        let mut phys_regs: Vec<(&'static str, u16, ExprId)> = Vec::new();
        for info in classes {
            let id = RegClassId::new(info);
            for &index in info.registers {
                if !phys_regs
                    .iter()
                    .any(|&(c, i, _)| c == info.name && i == index)
                {
                    let handle = phys_expr(context, (id, index));
                    phys_regs.push((info.name, index, handle));
                }
            }
        }
        for &(class_name, index) in hardwired_zeros {
            if !phys_regs
                .iter()
                .any(|&(c, i, _)| c == class_name && i == index)
                && let Some(info) = classes.iter().find(|c| c.name == class_name)
            {
                let handle = phys_expr(context, (RegClassId::new(info), index));
                phys_regs.push((class_name, index, handle));
            }
        }
        let class_ids: Vec<RegClassId> = classes.iter().map(RegClassId::new).collect();
        Self {
            table: Some(table),
            features,
            reg_classes,
            class_ids,
            phys_regs,
        }
    }

    pub fn features(&self) -> &[&'static str] {
        &self.features
    }

    pub fn reg_classes(&self) -> &[(&'static str, u32)] {
        &self.reg_classes
    }

    pub fn phys_regs(&self) -> &[(&'static str, u16, ExprId)] {
        &self.phys_regs
    }
}

crate::register_pass!(InstructionSelectPass, "instruction-select");

impl Pass for InstructionSelectPass {
    fn name(&self) -> &'static str {
        "instruction-select"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        let Some(table) = self.table else {
            return Ok(CompiledPass::empty());
        };
        let compiled = CompiledPass::from_bitcode(table.bitcode, Vec::new())?
            .with_extern_kinds((table.extern_kinds)())
            .with_backend(std::sync::Arc::new(
                crate::backend_commit::BackendPassConfig {
                    features: self.features.clone(),
                    reg_classes: self.reg_classes.clone(),
                    classes: self.class_ids.clone(),
                    isel_table: Some(table),
                    ..Default::default()
                },
            ));
        Ok(compiled)
    }
}
