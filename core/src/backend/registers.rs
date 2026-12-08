use std::collections::HashMap;

use tir::expr::{ExprId, ExprView};
use tir::ty::{Ctor, Kind, Param, TypeArg, TypeCtor, TypeSpelling};
use tir::{Context, Error, OpHandle, TypeId, ValueId, parse::Span};
use tir_symbolic::term::{no_carrier, valid};

use crate::backend::regalloc::RegClassId;
use crate::backend::{InstrInfo, MachineInstruction};

/// A physical register's architectural view and encoding index.
pub type PhysReg = (RegClassId, u16);

/// How an instruction operand or implicit register accesses a physical register.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RegRole {
    None,
    Use,
    Def,
    ReadWrite,
    Clobber,
}

/// A fixed architectural register touched by an instruction without appearing in its operands.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ImplicitReg {
    pub class: RegClassId,
    pub index: u16,
    pub role: RegRole,
}

/// Term constructor names for backend physical registers and register allocation metadata.
pub const PHYS_REG_TERM: &str = "asm.phys_reg";
pub const REG_ASSIGN_TERM: &str = "asm.reg_assign";
pub const SLOT_PIN_TERM: &str = "asm.slot_pin";
pub const SPILL_SLOT_TERM: &str = "asm.spill_slot";

/// Metadata keys carried on machine operations and functions.
pub const CLOBBERS_KEY: &str = "clobbers";
pub const USES_KEY: &str = "uses";
pub const ASSIGNMENT_KEY: &str = "assignment";
pub const SPILL_SLOTS_KEY: &str = "spill_slots";
pub const PINS_KEY: &str = "pins";

/// Encode a physical register as an open dialect term `asm.phys_reg(dialect, class, index)`.
pub fn phys_expr(context: &Context, (class, index): PhysReg) -> ExprId {
    let dialect = context.intern(class.dialect());
    let name = context.intern(class.name());
    let d_expr = context.expr(ExprView::String(dialect));
    let n_expr = context.expr(ExprView::String(name));
    let i_expr = context.expr(ExprView::Int(i64::from(index)));
    let ctor = context.intern(PHYS_REG_TERM);
    context.expr(ExprView::Term {
        name: ctor,
        args: Box::new([d_expr, n_expr, i_expr]),
    })
}

/// Decode a `Term("asm.phys_reg", [String(dialect), String(class), Int(index)])` expression.
pub fn decode_phys_expr(context: &Context, expr: ExprId) -> Option<PhysReg> {
    let (d_sid, c_sid, idx) = context
        .view()
        .decode_phys_term_parts(expr, PHYS_REG_TERM)?;
    let index = u16::try_from(idx).ok()?;
    let class = context
        .registry()
        .find_reg_class_str_ids(context.table_cell(), d_sid, c_sid)?;
    Some((class, index))
}

/// Decode a decoded [`ExprView`] representing `asm.phys_reg`.
pub fn decode_phys_view(context: &Context, view: &ExprView) -> Option<PhysReg> {
    let ExprView::Term { name, args } = view else {
        return None;
    };
    if args.len() != 3 || !context.resolve_eq(*name, PHYS_REG_TERM) {
        return None;
    }
    let v = context.view();
    let ExprView::String(dialect_sym) = v.expr(args[0]) else {
        return None;
    };
    let ExprView::String(class_sym) = v.expr(args[1]) else {
        return None;
    };
    let ExprView::Int(index) = v.expr(args[2]) else {
        return None;
    };
    let index = u16::try_from(index).ok()?;
    let class = context
        .registry()
        .find_reg_class_syms(dialect_sym, class_sym)?;
    Some((class, index))
}

/// Read a physical register from a named operand port (or metadata fallback) of `op`.
pub fn register_operand(op: &OpHandle, name: &str) -> Option<PhysReg> {
    let view = op.field_view(name)?;
    decode_phys_view(&op.context, &view)
}

/// Ordered SSA and physical register accesses of one operation.
#[derive(Clone, Debug, Default)]
pub struct OpRegs {
    pub defs: Vec<ValueId>,
    pub uses: Vec<ValueId>,
    pub phys_defs: Vec<PhysReg>,
    pub phys_uses: Vec<PhysReg>,
}

/// Read the data ports, physical register literals, and additional register uses and clobbers.
pub fn op_regs(op: &OpHandle) -> OpRegs {
    let instruction = op.clone().as_interface::<dyn MachineInstruction>();
    op_regs_with_info(
        op,
        instruction.as_ref().map(|instruction| instruction.info()),
    )
}

fn op_regs_with_info(op: &OpHandle, info: Option<&InstrInfo>) -> OpRegs {
    let mut regs = OpRegs {
        defs: op.value_results().to_vec(),
        uses: op.value_operands().to_vec(),
        phys_defs: Vec::new(),
        phys_uses: Vec::new(),
    };
    for &(name, role) in info.into_iter().flat_map(|info| info.register_operands) {
        if let Some(register) = register_operand(op, name) {
            if matches!(role, RegRole::Def | RegRole::ReadWrite) {
                regs.phys_defs.push(register);
            }
            if matches!(role, RegRole::Use | RegRole::ReadWrite) {
                regs.phys_uses.push(register);
            }
        }
    }
    let physical = |key: &str, into: &mut Vec<PhysReg>| {
        let Some(ExprView::List(items)) = op.field_view(key) else {
            return;
        };
        for &item in items.iter() {
            if let Some(reg) = decode_phys_expr(&op.context, item) {
                into.push(reg);
            }
        }
    };
    physical(CLOBBERS_KEY, &mut regs.phys_defs);
    physical(USES_KEY, &mut regs.phys_uses);
    regs
}

/// Include the instruction behavior's fixed registers and reads implied by
/// writes that preserve the rest of a physical register.
pub fn execution_regs(op: &OpHandle) -> OpRegs {
    let instruction = op.clone().as_interface::<dyn MachineInstruction>();
    let info = instruction.as_ref().map(|instruction| instruction.info());
    let mut regs = op_regs_with_info(op, info);
    let implicit_regs = info.map_or(&[][..], |info| info.implicit_regs);
    for implicit in implicit_regs {
        let register = (implicit.class, implicit.index);
        match implicit.role {
            RegRole::None => {}
            RegRole::Def | RegRole::Clobber => regs.phys_defs.push(register),
            RegRole::Use => regs.phys_uses.push(register),
            RegRole::ReadWrite => {
                regs.phys_uses.push(register);
                regs.phys_defs.push(register);
            }
        }
    }
    regs.phys_uses.extend(
        regs.phys_defs
            .iter()
            .copied()
            .filter(|(class, _)| class.view.merge),
    );
    regs
}

fn collect_instr_phys_regs(
    op: &OpHandle,
    info: &'static InstrInfo,
    expr_ops: &[ExprId],
    has_meta: bool,
    need_uses: bool,
    phys_defs: &mut Vec<PhysReg>,
    phys_uses: &mut Vec<PhysReg>,
) {
    if !info.register_operands.is_empty() {
        let view = op.context.view();
        let any_term = expr_ops.iter().any(|&e| view.is_term_expr(e))
            || (has_meta && op.meta().iter().any(|m| view.is_term_expr(m.value)));
        if any_term {
            for &(name, role) in info.register_operands {
                if let Some(register) = register_operand(op, name) {
                    if matches!(role, RegRole::Def | RegRole::ReadWrite) {
                        phys_defs.push(register);
                    }
                    if need_uses && matches!(role, RegRole::Use | RegRole::ReadWrite) {
                        phys_uses.push(register);
                    }
                }
            }
        }
    }
    for implicit in info.implicit_regs {
        let register = (implicit.class, implicit.index);
        match implicit.role {
            RegRole::None => {}
            RegRole::Def | RegRole::Clobber => phys_defs.push(register),
            RegRole::Use => {
                if need_uses {
                    phys_uses.push(register);
                }
            }
            RegRole::ReadWrite => {
                if need_uses {
                    phys_uses.push(register);
                }
                phys_defs.push(register);
            }
        }
    }
}

// Fast-path physical register extraction reusing caller buffers and a pre-fetched
// `InstrInfo` without allocating SSA `defs`/`uses` vectors or boxing `MachineInstruction`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn execution_phys_regs_into(
    op: &OpHandle,
    kind: crate::NativeIdentity,
    expr_ops: &[ExprId],
    info: Option<&'static InstrInfo>,
    has_meta: bool,
    need_uses: bool,
    phys_defs: &mut Vec<PhysReg>,
    phys_uses: &mut Vec<PhysReg>,
) {
    phys_defs.clear();
    phys_uses.clear();
    if let Some(info) = info {
        collect_instr_phys_regs(op, info, expr_ops, has_meta, need_uses, phys_defs, phys_uses);
    }
    if (kind == <crate::backend::VcallOp as crate::Operation>::native_identity()
        || kind == <crate::backend::VcallIndirectOp as crate::Operation>::native_identity())
        && let Some(ExprView::List(items)) = op.field_view(CLOBBERS_KEY)
    {
        for &item in items.iter() {
            if let Some(reg) = decode_phys_expr(&op.context, item) {
                phys_defs.push(reg);
            }
        }
    }
    if has_meta {
        if let Some(ExprView::List(items)) = op.meta_view(CLOBBERS_KEY) {
            for &item in items.iter() {
                if let Some(reg) = decode_phys_expr(&op.context, item) {
                    phys_defs.push(reg);
                }
            }
        }
        if need_uses && let Some(ExprView::List(items)) = op.meta_view(USES_KEY) {
            for &item in items.iter() {
                if let Some(reg) = decode_phys_expr(&op.context, item) {
                    phys_uses.push(reg);
                }
            }
        }
    }
    if need_uses {
        phys_uses.extend(
            phys_defs
                .iter()
                .copied()
                .filter(|(class, _)| class.view.merge),
        );
    }
}

static REG: Ctor = Ctor::new(TypeCtor {
    dialect: "backend",
    name: "reg",
    params: &[
        ("target", Param::One(Kind::Sym)),
        ("class", Param::One(Kind::Sym)),
    ],
    kind: Kind::Data,
    validate: valid,
    carrier: no_carrier,
});

/// The type of a virtual register: `backend.reg<target, class>` written `!<dialect>.<class>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegClassType(RegClassId);

impl RegClassType {
    #[allow(clippy::new_ret_no_self)]
    pub fn new(context: &Context, class: RegClassId) -> TypeId {
        let terms = context.terms();
        let args = vec![
            TypeArg::Sym(terms.name(class.dialect())),
            TypeArg::Sym(terms.name(class.name())),
        ];
        context.registry_mut().note_reg_class(class);
        terms.intern(REG.id(terms), args).expect("a register class")
    }

    pub fn view(context: &Context, ty: TypeId) -> Option<Self> {
        let terms = context.terms();
        if !REG.is(terms, ty) {
            return None;
        }
        let name = |index| match terms.arg(ty, index) {
            Some(TypeArg::Sym(name)) => Some(name),
            _ => None,
        };
        context
            .registry()
            .find_reg_class(name(0)?, name(1)?)
            .map(Self)
    }

    pub fn class(&self) -> RegClassId {
        self.0
    }

    pub fn spelling(terms: &crate::ty::Terms) -> TypeSpelling {
        TypeSpelling {
            ctor: REG.id(terms),
            keys: &[],
            parse: |mnemonic, parser, _| {
                Err((
                    Span(parser.pos()),
                    Error::UnknownType(String::new(), mnemonic.to_string()),
                ))
            },
            print: |spellings, ty, fmt| {
                let name = |index| match spellings.terms().arg(ty, index) {
                    Some(TypeArg::Sym(name)) => spellings.terms().name_text(name),
                    _ => unreachable!("a register class names its target and class"),
                };
                fmt.write(format!("{}.{}", name(0), name(1)))
            },
            variadic_tail: false,
        }
    }
}

pub fn reg_class_type_parser(
    classes: &'static [crate::backend::regalloc::RegClassInfo],
    dialect: &'static str,
) -> impl for<'src> Fn(
    &str,
    &mut tir::parse::text::Parser<'src>,
    &Context,
) -> Result<TypeId, (Span, Error)> {
    move |mnemonic, parser, context| {
        classes
            .iter()
            .find(|class| class.name == mnemonic)
            .map(|class| RegClassType::new(context, RegClassId::new(class)))
            .ok_or_else(|| {
                (
                    Span(parser.pos()),
                    Error::UnknownType(dialect.to_string(), mnemonic.to_string()),
                )
            })
    }
}

pub fn value_class(context: &Context, value: ValueId) -> Option<RegClassId> {
    let view = context.view();
    view.has_value(value)
        .then(|| type_class(context, view.get_value(value).ty()))
        .flatten()
}

pub fn type_class(context: &Context, ty: TypeId) -> Option<RegClassId> {
    if crate::builtin::StateType::view(ty).is_some() {
        return None;
    }
    RegClassType::view(context, ty).map(|reg| reg.class())
}

/// The register each SSA value was allocated to, stored in `assignment` metadata.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RegAssignment(HashMap<ValueId, PhysReg, tir_adt::FxBuildHasher>);

/// Parse `spill_slots` metadata from `op`, validating each `asm.spill_slot(%v, slot)` entry.
pub fn spill_slots_of(op: &OpHandle) -> Result<Vec<(ValueId, i64)>, Error> {
    let Some(view) = op.meta_view(SPILL_SLOTS_KEY) else {
        return Ok(Vec::new());
    };
    let ExprView::List(entries) = view else {
        return Err(Error::VerificationError(format!(
            "{} has malformed '{SPILL_SLOTS_KEY}' metadata",
            op.name().as_str()
        )));
    };
    let ctx = &op.context;
    let ir = ctx.view();
    let mut out = Vec::with_capacity(entries.len());
    for &entry in entries.iter() {
        let ExprView::Term { name, args } = ir.expr(entry) else {
            return Err(Error::VerificationError(format!(
                "{} has malformed entry in '{SPILL_SLOTS_KEY}'",
                op.name().as_str()
            )));
        };
        if args.len() != 2 || !ctx.resolve_eq(name, SPILL_SLOT_TERM) {
            return Err(Error::VerificationError(format!(
                "{} has malformed term in '{SPILL_SLOTS_KEY}'",
                op.name().as_str()
            )));
        }
        let ExprView::Val(value) = ir.expr(args[0]) else {
            return Err(Error::VerificationError(format!(
                "{} has non-value key in '{SPILL_SLOTS_KEY}'",
                op.name().as_str()
            )));
        };
        let ExprView::Int(slot) = ir.expr(args[1]) else {
            return Err(Error::VerificationError(format!(
                "%{} has non-integer spill slot in '{SPILL_SLOTS_KEY}'",
                value.number()
            )));
        };
        if slot < 0 {
            return Err(Error::VerificationError(format!(
                "%{} has negative spill slot in '{SPILL_SLOTS_KEY}'",
                value.number()
            )));
        }
        out.push((value, slot));
    }
    Ok(out)
}

/// The physical register the slot named `name` of `op` is pinned to in `pins` metadata.
pub fn slot_pin(op: &OpHandle, name: &str) -> Option<PhysReg> {
    let ExprView::List(pins) = op.meta_view(PINS_KEY)? else {
        return None;
    };
    let ctx = &op.context;
    let ir = ctx.view();
    for &entry in pins.iter() {
        if let ExprView::Term { name: ctor, args } = ir.expr(entry)
            && args.len() == 2
            && ctx.resolve_eq(ctor, SLOT_PIN_TERM)
            && let ExprView::String(slot_sym) = ir.expr(args[0])
            && ctx.resolve_eq(slot_sym, name)
        {
            return decode_phys_expr(ctx, args[1]);
        }
    }
    None
}

impl RegAssignment {
    pub fn get(&self, value: ValueId) -> Option<PhysReg> {
        self.0.get(&value).copied()
    }

    pub fn insert(&mut self, value: ValueId, register: PhysReg) {
        self.0.insert(value, register);
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (ValueId, PhysReg)> + '_ {
        self.0.iter().map(|(value, register)| (*value, *register))
    }

    /// Read the assignment map carried in `key` metadata (`ASSIGNMENT_KEY`).
    pub fn of_op(op: &OpHandle, key: &str) -> Self {
        let Some(ExprView::List(entries)) = op.meta_view(key) else {
            return Self::default();
        };
        let ctx = &op.context;
        let ir = ctx.view();
        Self(
            entries
                .iter()
                .filter_map(|&entry| {
                    let ExprView::Term { name, args } = ir.expr(entry) else {
                        return None;
                    };
                    if args.len() != 2 || !ctx.resolve_eq(name, REG_ASSIGN_TERM) {
                        return None;
                    }
                    let ExprView::Val(value) = ir.expr(args[0]) else {
                        return None;
                    };
                    let reg = decode_phys_expr(ctx, args[1])?;
                    Some((value, reg))
                })
                .collect(),
        )
    }

    /// Encode this assignment deterministically as a typed metadata list expression.
    pub fn to_expr(&self, context: &Context) -> ExprId {
        let mut entries: Vec<(ValueId, PhysReg)> = self.iter().collect();
        entries.sort_by_key(|(value, _)| value.number());
        let ctor = context.intern(REG_ASSIGN_TERM);
        let items: Box<[ExprId]> = entries
            .into_iter()
            .map(|(value, reg)| {
                let v = context.expr(ExprView::Val(value));
                let r = phys_expr(context, reg);
                context.expr(ExprView::Term {
                    name: ctor,
                    args: Box::new([v, r]),
                })
            })
            .collect();
        context.expr(ExprView::List(items))
    }
}

impl FromIterator<(ValueId, PhysReg)> for RegAssignment {
    fn from_iter<I: IntoIterator<Item = (ValueId, PhysReg)>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}
