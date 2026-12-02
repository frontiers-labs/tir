use std::collections::HashMap;

use tir::attributes::{AttributeRole, AttributeValue, RegisterAttr};
use tir::ty::{Ctor, Kind, Param, TypeArg, TypeCtor, TypeSpelling};
use tir::{Context, Error, OpHandle, TypeId, ValueId, parse::Span};
use tir_symbolic::term::{no_carrier, valid};

use crate::backend::regalloc::RegClassId;
use crate::backend::{InstrInfo, MachineInstruction};

/// A physical register's architectural view and encoding index.
pub type PhysReg = (RegClassId, u16);

/// The array of physical registers an operation destroys, such as caller-saved registers.
pub const CLOBBERS_ATTR: &str = stringify!(clobbers);
/// The array of additional physical registers an operation reads.
pub const USES_ATTR: &str = stringify!(uses);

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
    for &(name, role) in info.into_iter().flat_map(|info| info.register_attrs) {
        if let Some(register) = register_attr(op, name) {
            if matches!(role, AttributeRole::Def | AttributeRole::ReadWrite) {
                regs.phys_defs.push(register);
            }
            if matches!(role, AttributeRole::Use | AttributeRole::ReadWrite) {
                regs.phys_uses.push(register);
            }
        }
    }
    let physical = |attr: &str, into: &mut Vec<PhysReg>| {
        op.context.view().with_attr(op.id, attr, |registers| {
            let AttributeValue::Array(registers) = registers else {
                return;
            };
            for register in registers.iter() {
                if let AttributeValue::Register(RegisterAttr::Physical { class, index }) = register
                {
                    into.push((*class, *index));
                }
            }
        });
    };
    physical(CLOBBERS_ATTR, &mut regs.phys_defs);
    physical(USES_ATTR, &mut regs.phys_uses);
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
            AttributeRole::None => {}
            AttributeRole::Def | AttributeRole::Clobber => regs.phys_defs.push(register),
            AttributeRole::Use => regs.phys_uses.push(register),
            AttributeRole::ReadWrite => {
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

/// The type of a virtual register: its register class, the term
/// `backend.reg<target, class>` written `!<dialect>.<class>` (`!x86_64.GPR`).
///
/// Every value a machine instruction reads or writes carries one, so a value's
/// class is a type read rather than a search for an attribute naming it. Targets
/// register one parse key per class through [`reg_class_type_parser`].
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
        // A term holds the class's names; its register table is reachable
        // only through the context's registry.
        context.registry_mut().note_reg_class(class);
        terms.intern(REG.id(terms), args).expect("a register class")
    }

    /// The class `ty` is, when it was made through [`RegClassType::new`].
    pub fn view(context: &Context, ty: TypeId) -> Option<Self> {
        let terms = context.terms();
        if !REG.is(terms, ty) {
            return None;
        }
        let name = |index| match terms.arg(ty, index) {
            Some(TypeArg::Sym(name)) => Some(name),
            _ => None,
        };
        context.registry().reg_class(name(0)?, name(1)?).map(Self)
    }

    pub fn class(&self) -> RegClassId {
        self.0
    }

    /// Prints `target.class`; a target parses its classes through
    /// [`reg_class_type_parser`], so the spelling lists no keys.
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

/// The [`tir::TypeParser`] a target registers under each of its register class
/// names, resolving the mnemonic against the target's own class table so two
/// targets declaring a `GPR` stay distinct.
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

/// The register class `value` holds, or `None` if it is not a register — or no
/// longer exists, which printing a stale reference must survive.
pub fn value_class(context: &Context, value: ValueId) -> Option<RegClassId> {
    let view = context.view();
    view.has_value(value)
        .then(|| type_class(context, view.get_value(value).ty()))
        .flatten()
}

/// The register class `ty` denotes, or `None` if it is not a register class type.
pub fn type_class(context: &Context, ty: TypeId) -> Option<RegClassId> {
    if crate::builtin::StateType::view(ty).is_some() {
        return None;
    }
    RegClassType::view(context, ty).map(|reg| reg.class())
}

/// Read an assembly operand attribute without constructing a register IR entity.
pub fn register_attr(op: &OpHandle, name: &str) -> Option<PhysReg> {
    match op.attr(name)? {
        AttributeValue::Register(RegisterAttr::Physical { class, index }) => Some((class, index)),
        _ => None,
    }
}

/// The register a function's values were allocated, written onto its
/// `asm.symbol` by register allocation and read by assembly printing and
/// encoding. Partial before allocation — precoloring pins entries — and total
/// over the function's register-typed values after it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RegAssignment(HashMap<ValueId, PhysReg>);

/// The attribute the total assignment is carried in, written by register
/// allocation onto the function's `asm.symbol` or `func.func`.
pub const ASSIGNMENT_ATTR: &str = "assignment";

/// The stack slots assigned to spilled values, written by register allocation
/// onto the enclosing `asm.symbol` or `func.func` as `[[%v, slot], ...]`.
pub const SPILL_SLOTS_ATTR: &str = "spill_slots";

/// Parse `spill_slots` from `op`, validating that each entry is `[%v, slot]`
/// with a nonnegative slot index.
pub fn spill_slots_of(op: &OpHandle) -> Result<Vec<(ValueId, i64)>, Error> {
    let Some(attr) = op.attr(SPILL_SLOTS_ATTR) else {
        return Ok(Vec::new());
    };
    let AttributeValue::Array(entries) = attr else {
        return Err(Error::VerificationError(format!(
            "{} has malformed '{SPILL_SLOTS_ATTR}' attribute",
            op.name().as_str()
        )));
    };
    let mut out = Vec::with_capacity(entries.len());
    for entry in entries.iter() {
        let AttributeValue::Array(pair) = entry else {
            return Err(Error::VerificationError(format!(
                "{} has malformed entry in '{SPILL_SLOTS_ATTR}'",
                op.name().as_str()
            )));
        };
        if pair.len() != 2 {
            return Err(Error::VerificationError(format!(
                "{} has malformed pair in '{SPILL_SLOTS_ATTR}'",
                op.name().as_str()
            )));
        }
        let AttributeValue::Value(value) = pair[0] else {
            return Err(Error::VerificationError(format!(
                "{} has non-value key in '{SPILL_SLOTS_ATTR}'",
                op.name().as_str()
            )));
        };
        let slot = match pair[1] {
            AttributeValue::Int(slot) if slot >= 0 => slot,
            AttributeValue::UInt(slot) => i64::try_from(slot).map_err(|_| {
                Error::VerificationError(format!(
                    "%{} has out-of-range spill slot in '{SPILL_SLOTS_ATTR}'",
                    value.number()
                ))
            })?,
            _ => {
                return Err(Error::VerificationError(format!(
                    "%{} has negative or non-integer spill slot in '{SPILL_SLOTS_ATTR}'",
                    value.number()
                )));
            }
        };
        out.push((value, slot));
    }
    Ok(out)
}

/// The attribute an instruction carries its pre-coloring constraints in: the
/// physical register each named register slot must hold. A pin belongs to the
/// slot, not to the value in it — a rewrite that renames the value leaves the
/// instruction's requirement where it was.
pub const PINS_ATTR: &str = "pins";

/// The register the slot named `name` of `op` is pinned to.
pub fn slot_pin(op: &OpHandle, name: &str) -> Option<PhysReg> {
    let AttributeValue::Dict(pins) = op.attr(PINS_ATTR)? else {
        return None;
    };
    match pins.get(name)? {
        AttributeValue::Register(RegisterAttr::Physical { class, index }) => Some((*class, *index)),
        _ => None,
    }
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

    /// The map `op` carries under `attr` ([`ASSIGNMENT_ATTR`]), empty when it
    /// carries none.
    pub fn of_op(op: &OpHandle, attr: &str) -> Self {
        let Some(AttributeValue::Array(entries)) = op.attr(attr) else {
            return Self::default();
        };
        Self(
            entries
                .iter()
                .filter_map(|entry| match entry {
                    AttributeValue::Register(RegisterAttr::Assigned {
                        value,
                        class,
                        index,
                    }) => Some((*value, (*class, *index))),
                    _ => None,
                })
                .collect(),
        )
    }

    /// The attribute form, ordered by value so emission is deterministic.
    pub fn to_attribute(&self) -> AttributeValue {
        let mut entries: Vec<(ValueId, PhysReg)> = self.iter().collect();
        entries.sort_by_key(|(value, _)| value.number());
        AttributeValue::Array(
            entries
                .into_iter()
                .map(|(value, (class, index))| {
                    AttributeValue::Register(RegisterAttr::Assigned {
                        value,
                        class,
                        index,
                    })
                })
                .collect::<Vec<_>>()
                .into(),
        )
    }
}

impl FromIterator<(ValueId, PhysReg)> for RegAssignment {
    fn from_iter<I: IntoIterator<Item = (ValueId, PhysReg)>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}

/// A physical register as the attribute a machine op's slot names it with.
pub fn phys_attr(register: PhysReg) -> AttributeValue {
    AttributeValue::Register(RegisterAttr::Physical {
        class: register.0,
        index: register.1,
    })
}
