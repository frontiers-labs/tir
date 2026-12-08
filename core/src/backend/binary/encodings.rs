//! Table-driven instruction encoders and decoders.
//!
//! TMDL emits one spec per instruction instead of a generated function; these
//! engines interpret the spec. An instruction's encoding is a list of *shapes*:
//! fixed bit maps, each with the guard over the operands that selects it. Bit
//! placement within a shape is described as runs: operand bits
//! `[op_lo, op_lo + width)` map to word bits `[word_lo, word_lo + width)`.
//!
//! A fixed-width ISA has one shape per instruction, guarded by [`Guard::True`].
//! A prefix ISA has several — an x86 `mov` is two or three bytes depending on
//! the register indices — and the guards are what the hand-written
//! encoding-only twins used to be.

use tir::backend::{RegAssignment, decode_phys_view, phys_expr};
use tir::expr::{ExprId, ExprView};
use tir::{Context, NewOp, OpHandle, OpId};

use crate::backend::binary::{BinaryEmitError, EncodedFixup, EncodedInst, FixupTarget};
use crate::backend::regalloc::RegClassId;

/// One contiguous run of an operand's bits placed into the encoded word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FieldRun {
    pub op_lo: u16,
    pub word_lo: u16,
    pub width: u16,
}

fn run_mask(width: u16) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

fn scatter(word: &mut u128, value: u128, runs: &[FieldRun]) {
    for run in runs {
        *word |= ((value >> run.op_lo as u32) & run_mask(run.width)) << run.word_lo as u32;
    }
}

fn gather(word: u32, runs: &[FieldRun]) -> u64 {
    let mut value: u64 = 0;
    for run in runs {
        value |= (((word >> run.word_lo as u32) as u64) & run_mask(run.width) as u64)
            << run.op_lo as u32;
    }
    value
}

/// How a [`Guard::Cmp`] reads its operand.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    ULt,
    ULe,
    UGt,
    UGe,
}

/// The condition under which an [`EncodeShape`] is the encoding, as a test over
/// the instruction's operands.
///
/// A leaf reads its operand as the `width`-bit pattern the instruction word
/// holds, which is what TMDL decided the shapes over: the two spellings of one
/// pattern (`-1` and `0xFF` for a `bits<8>` operand) pick the same shape.
///
/// An operand with no value yet — an unplaced register, or a symbol or branch
/// target resolved only at layout time — leaves a test over it undecided, and a
/// shape whose guard is undecided is not selected. The exception is the fit
/// tests, which a fixup answers "no": a symbol needs the widest immediate the
/// instruction spells.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Guard {
    True,
    Not(&'static Guard),
    And(&'static [Guard]),
    Or(&'static [Guard]),
    /// Bit `bit` of the operand's encoded value is set.
    Bit {
        op: &'static str,
        bit: u16,
    },
    /// The operand's bits `[lo, hi]` equal `value`.
    SliceEq {
        op: &'static str,
        lo: u16,
        hi: u16,
        value: u128,
    },
    /// The `width`-bit operand is representable in `bits` bits, two's
    /// complement.
    SignedFits {
        op: &'static str,
        width: u16,
        bits: u16,
    },
    /// The `width`-bit operand is representable in `bits` bits, unsigned.
    UnsignedFits {
        op: &'static str,
        width: u16,
        bits: u16,
    },
    /// The `width`-bit operand compares to `value`. Both are read at
    /// `cmp_width` bits, the wider of the two as the condition spelled them,
    /// so the operand zero-extends into the comparison.
    Cmp {
        op: &'static str,
        width: u16,
        cmp_width: u16,
        cmp: CmpOp,
        value: i128,
    },
    /// Two operands spell the same `width`-bit pattern.
    Same {
        a: &'static str,
        b: &'static str,
        width: u16,
    },
}

/// What a guard evaluates to. Undecided when it reads an operand that has no
/// value yet.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Truth {
    No,
    Yes,
    Undecided,
}

impl Truth {
    fn of(value: bool) -> Truth {
        match value {
            true => Truth::Yes,
            false => Truth::No,
        }
    }

    fn not(self) -> Truth {
        match self {
            Truth::No => Truth::Yes,
            Truth::Yes => Truth::No,
            Truth::Undecided => Truth::Undecided,
        }
    }
}

/// What one operand of the instruction being encoded holds.
enum Operand {
    /// The bits to scatter, and the same value read as a signed integer.
    Known { bits: u128, signed: i128 },
    /// A symbol or branch target: its bits stay zero until layout resolves it.
    Fixup(FixupTarget),
    /// No value at all: an unplaced register, or an absent attribute.
    Missing,
}

#[derive(Clone, Copy)]
enum OperandSource<'a> {
    Op(&'a OpHandle),
    OpFast {
        op: &'a OpHandle,
        ports: &'static [crate::ir_schema::PortDesc],
        exprs: &'a [ExprId],
    },
    Named(&'a Context, &'a [(&'static str, ExprId)]),
}

impl OperandSource<'_> {
    fn context(&self) -> &Context {
        match self {
            Self::Op(op) | Self::OpFast { op, .. } => &op.context,
            Self::Named(context, _) => context,
        }
    }

    fn resolve_operand(&self, name: &str) -> Operand {
        let ctx = self.context();
        match self {
            Self::OpFast { op, ports, exprs } => {
                if let Some(idx) = ports.iter().position(|p| p.name == name)
                    && let Some(&expr) = exprs.get(idx)
                {
                    return operand_from_expr(ctx, expr);
                }
                match op.meta_view(name) {
                    Some(ref view) => operand_from_view(ctx, view),
                    None => Operand::Missing,
                }
            }
            Self::Op(op) => match op.field_view(name) {
                Some(ref view) => operand_from_view(ctx, view),
                None => Operand::Missing,
            },
            Self::Named(_, operands) => match operands.iter().find(|(field, _)| *field == name) {
                Some(&(_, expr)) => operand_from_expr(ctx, expr),
                None => Operand::Missing,
            },
        }
    }
}

fn operand_from_expr(ctx: &Context, expr: ExprId) -> Operand {
    let ir = ctx.view();
    if let Some((_, _, idx)) = ir.decode_phys_term_parts(expr, crate::backend::PHYS_REG_TERM)
        && let Ok(index) = u16::try_from(idx)
    {
        return Operand::Known {
            bits: u128::from(index),
            signed: i128::from(index),
        };
    }
    let view = ir.expr(expr);
    operand_from_view(ctx, &view)
}

fn operand_from_view(ctx: &Context, view: &ExprView) -> Operand {
    if let Some((_, index)) = decode_phys_view(ctx, view) {
        Operand::Known {
            bits: u128::from(index),
            signed: i128::from(index),
        }
    } else {
        match view {
            ExprView::Int(v) => Operand::Known {
                bits: *v as u128,
                signed: i128::from(*v),
            },
            ExprView::Bits(b) => Operand::Known {
                bits: u128::from(b.to_u64()),
                signed: i128::from(b.to_u64()),
            },
            ExprView::String(s) => Operand::Fixup(FixupTarget::Symbol(ctx.resolve(*s))),
            ExprView::Block(b) => Operand::Fixup(FixupTarget::Block(*b)),
            _ => Operand::Missing,
        }
    }
}

/// The operand values of one instruction, resolved once and shared by the
/// guards that select a shape and the fields that spell it.
struct Operands<'a> {
    source: OperandSource<'a>,
    resolved: smallvec::SmallVec<[(&'static str, Operand); 6]>,
}

impl<'a> Operands<'a> {
    fn new(source: OperandSource<'a>) -> Self {
        Operands {
            source,
            resolved: smallvec::SmallVec::new(),
        }
    }

    fn get(&mut self, name: &'static str) -> &Operand {
        if let Some(index) = self
            .resolved
            .iter()
            .position(|(held, _)| std::ptr::eq(*held, name) || *held == name)
        {
            return &self.resolved[index].1;
        }
        let value = self.source.resolve_operand(name);
        self.resolved.push((name, value));
        &self.resolved.last().expect("just pushed").1
    }

    fn pattern(&mut self, name: &'static str, width: u16) -> Option<u128> {
        match self.get(name) {
            Operand::Known { bits, .. } => Some(bits & run_mask(width)),
            _ => None,
        }
    }

    fn is_fixup(&mut self, name: &'static str) -> bool {
        matches!(self.get(name), Operand::Fixup(_))
    }
}

fn fixup_fits(operands: &mut Operands, op: &'static str) -> Truth {
    match operands.is_fixup(op) {
        true => Truth::No,
        false => Truth::Undecided,
    }
}

fn signed(pattern: u128, width: u16) -> i128 {
    match width > 0 && width < 128 && pattern >> (width - 1) & 1 == 1 {
        true => pattern as i128 | !(run_mask(width) as i128),
        false => pattern as i128,
    }
}

impl Guard {
    fn holds(&self, operands: &mut Operands) -> Truth {
        match self {
            Guard::True => Truth::Yes,
            Guard::Not(guard) => guard.holds(operands).not(),
            Guard::And(guards) => {
                let mut acc = Truth::Yes;
                for guard in *guards {
                    match guard.holds(operands) {
                        Truth::No => return Truth::No,
                        Truth::Undecided => acc = Truth::Undecided,
                        Truth::Yes => {}
                    }
                }
                acc
            }
            Guard::Or(guards) => {
                let mut acc = Truth::No;
                for guard in *guards {
                    match guard.holds(operands) {
                        Truth::Yes => return Truth::Yes,
                        Truth::Undecided => acc = Truth::Undecided,
                        Truth::No => {}
                    }
                }
                acc
            }
            Guard::Bit { op, bit } => match operands.get(op) {
                Operand::Known { bits, .. } => Truth::of((*bits >> u32::from(*bit)) & 1 == 1),
                _ => Truth::Undecided,
            },
            Guard::SliceEq { op, lo, hi, value } => match operands.get(op) {
                Operand::Known { bits, .. } => {
                    let w = *hi - *lo + 1;
                    Truth::of(((*bits >> u32::from(*lo)) & run_mask(w)) == *value)
                }
                _ => Truth::Undecided,
            },
            Guard::SignedFits { op, width, bits } => match operands.pattern(op, *width) {
                Some(pattern) => {
                    let limit = 1i128 << (bits - 1);
                    Truth::of((-limit..limit).contains(&signed(pattern, *width)))
                }
                None => fixup_fits(operands, op),
            },
            Guard::UnsignedFits { op, width, bits } => match operands.pattern(op, *width) {
                Some(pattern) => Truth::of(pattern < 1u128 << bits),
                None => fixup_fits(operands, op),
            },
            Guard::Cmp {
                op,
                width,
                cmp_width,
                cmp,
                value,
            } => match operands.pattern(op, *width) {
                Some(pattern) => {
                    let rhs = *value as u128 & run_mask(*cmp_width);
                    let at = *cmp_width;
                    Truth::of(match cmp {
                        CmpOp::Eq => pattern == rhs,
                        CmpOp::Ne => pattern != rhs,
                        CmpOp::Lt => signed(pattern, at) < signed(rhs, at),
                        CmpOp::Le => signed(pattern, at) <= signed(rhs, at),
                        CmpOp::Gt => signed(pattern, at) > signed(rhs, at),
                        CmpOp::Ge => signed(pattern, at) >= signed(rhs, at),
                        CmpOp::ULt => pattern < rhs,
                        CmpOp::ULe => pattern <= rhs,
                        CmpOp::UGt => pattern > rhs,
                        CmpOp::UGe => pattern >= rhs,
                    })
                }
                None => Truth::Undecided,
            },
            Guard::Same { a, b, width } => {
                match (operands.pattern(a, *width), operands.pattern(b, *width)) {
                    (Some(a), Some(b)) => Truth::of(a == b),
                    _ => Truth::Undecided,
                }
            }
        }
    }
}

/// One operand's contribution to an instruction encoding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodeField {
    pub attr: &'static str,
    /// Immediate fit check for a field narrower than 64 bits: `(min, max)` for
    /// signed spellings, `umax` (exclusive) for unsigned. `None` for full-width
    /// fields and register operands.
    pub int_range: Option<(i64, i64, u64)>,
    /// Low bits the operand's `#[align]` declares zero; a value with any of
    /// them set has no encoding.
    pub align_mask: u128,
    /// Whether the operand declares `#[nonzero]`.
    pub nonzero: bool,
    pub runs: &'static [FieldRun],
}

/// Re-scatter of a resolved fixup value into one immediate field of a shape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PatchField {
    pub attr: &'static str,
    /// Signed fit check for the value; `None` for a full-width field.
    pub range: Option<(i64, i64)>,
    /// Operand bits below the lowest encoded bit are silently dropped by the
    /// scatter (e.g. bit 0 of RISC-V branch offsets); a value with any of them
    /// set cannot be represented.
    pub dropped_mask: u128,
    pub nonzero: bool,
    pub runs: &'static [FieldRun],
}

/// One fixed bit map of an instruction: the fixed bits, the operand fields
/// scattered into them, and the guard that selects this shape over the others.
pub struct EncodeShape {
    pub guard: Guard,
    pub const_word: u128,
    pub width_bytes: u8,
    pub fields: &'static [EncodeField],
    /// How to re-scatter a resolved fixup, per immediate field of this shape.
    pub patch: &'static [PatchField],
}

/// The encoding of one instruction: the shapes its operands choose between,
/// in the order the guards are tried.
pub struct EncodeSpec {
    pub shapes: &'static [EncodeShape],
    /// Encoded size in bytes over all shapes: `(min, max)`.
    pub width_bytes: (u8, u8),
}

fn select<'a>(operands: &mut Operands, spec: &'a EncodeSpec) -> Option<&'a EncodeShape> {
    spec.shapes
        .iter()
        .find(|shape| shape.guard.holds(operands) == Truth::Yes)
}

/// Encode physical assembly, rejecting SSA and graph operations.
pub fn encode_with(
    op: &OpHandle,
    spec: &EncodeSpec,
    _assignment: &RegAssignment,
) -> Result<EncodedInst, BinaryEmitError> {
    let mut bytes = Vec::new();
    let mut fixups = Vec::new();
    let _ = encode_into(op, spec, &mut bytes, &mut fixups)?;
    Ok(EncodedInst { bytes, fixups })
}

pub(crate) fn encode_into(
    op: &OpHandle,
    spec: &EncodeSpec,
    out_bytes: &mut Vec<u8>,
    out_fixups: &mut Vec<EncodedFixup>,
) -> Result<u8, BinaryEmitError> {
    let cannot_encode = || BinaryEmitError::CannotEncode {
        op: format!("{} {:?}", op.name(), op.expr_operands()),
    };
    let Some((kind, exprs)) = op
        .context
        .view()
        .physical_encode_operands(op.id, crate::backend::PHYS_REG_TERM)
    else {
        return Err(cannot_encode());
    };
    let source = if let Some(schema) = crate::registry::schema_for_kind(kind) {
        OperandSource::OpFast {
            op,
            ports: schema.desc.operands,
            exprs: &exprs,
        }
    } else {
        OperandSource::Op(op)
    };
    let (word, width) =
        encode_assembly_word(source, spec, out_fixups).ok_or_else(cannot_encode)?;
    out_bytes.extend_from_slice(&word.to_le_bytes()[..usize::from(width)]);
    Ok(width)
}

// Whether `operands` satisfy at least one encoding shape of `spec`.
pub(crate) fn can_encode_operands(
    context: &Context,
    operands: &[(&'static str, ExprId)],
    spec: &EncodeSpec,
) -> bool {
    let mut fixups = Vec::new();
    encode_assembly_word(OperandSource::Named(context, operands), spec, &mut fixups).is_some()
}

fn encode_assembly_word(
    source: OperandSource<'_>,
    spec: &EncodeSpec,
    fixups: &mut Vec<EncodedFixup>,
) -> Option<(u128, u8)> {
    let mut operands = Operands::new(source);
    let shape = select(&mut operands, spec)?;
    let mut word = shape.const_word;
    let start_fixups = fixups.len();
    for field in shape.fields {
        // Immediates written in assembly may be spelled signed or unsigned
        // (`-1` vs `0xFFF`), so accept either fit within the declared width.
        let (bits, signed) = match operands.get(field.attr) {
            Operand::Known { bits, signed } => (*bits, *signed),
            Operand::Fixup(target) => {
                let Some(patch) = shape.patch.iter().find(|p| p.attr == field.attr) else {
                    fixups.truncate(start_fixups);
                    return None;
                };
                fixups.push(EncodedFixup {
                    target: target.clone(),
                    patch,
                });
                continue;
            }
            Operand::Missing => {
                fixups.truncate(start_fixups);
                return None;
            }
        };
        if let Some((min, max, umax)) = field.int_range
            && !(i128::from(min)..i128::from(max)).contains(&signed)
            && bits >= u128::from(umax)
        {
            fixups.truncate(start_fixups);
            return None;
        }
        // A value the operand's declared constraints exclude is not encodable:
        // the scatter would drop the bits `#[align]` promises are zero.
        if bits & field.align_mask != 0 || (field.nonzero && bits == 0) {
            fixups.truncate(start_fixups);
            return None;
        }
        scatter(&mut word, bits, field.runs);
    }
    Some((word, shape.width_bytes))
}

/// How many bytes `op` encodes to: the width of the shape its operands select,
/// or the widest when none does — the same shape a fixup takes.
pub fn encoded_width(op: &OpHandle, spec: &EncodeSpec, _assignment: &RegAssignment) -> u8 {
    match spec.shapes {
        [shape] => shape.width_bytes,
        _ => {
            let mut operands = Operands::new(OperandSource::Op(op));
            select(&mut operands, spec).map_or(spec.width_bytes.1, |shape| shape.width_bytes)
        }
    }
}

/// Interprets a [`PatchField`] over the bytes of the instruction it was taken
/// from. `None` when the value does not fit the field (out of range, misaligned
/// or wider than the instruction).
pub fn patch_with(bytes: &mut [u8], value: i64, field: &PatchField) -> Option<()> {
    if let Some((min, max)) = field.range
        && !(min..max).contains(&value)
    {
        return None;
    }
    if (value as u128) & field.dropped_mask != 0 || (field.nonzero && value == 0) {
        return None;
    }
    let width_bits = bytes.len().min(16) * 8;
    if field
        .runs
        .iter()
        .any(|run| usize::from(run.word_lo + run.width) > width_bits)
    {
        return None;
    }
    let mut word: u128 = 0;
    for (i, b) in bytes.iter().enumerate().take(16) {
        word |= (*b as u128) << (8 * i);
    }
    scatter(&mut word, value as u128, field.runs);
    let out = word.to_le_bytes();
    let len = bytes.len().min(16);
    bytes[..len].copy_from_slice(&out[..len]);
    Some(())
}

/// What a decoded field becomes: a physical register of a fixed class, or a
/// raw integer immediate.
#[derive(Clone, Copy)]
pub enum DecodeFieldKind {
    Register(RegClassId),
    Int,
}

/// One operand's reconstruction from the encoded word.
#[derive(Clone, Copy)]
pub struct DecodeField {
    pub attr: &'static str,
    pub kind: DecodeFieldKind,
    pub runs: &'static [FieldRun],
}

/// One fixed bit map of an instruction, read backwards: the bits that identify
/// it and the operands gathered from the rest. The inverse of an
/// [`EncodeShape`]; a shape narrower than the fetch window fixes no bit above
/// its own width, so the bytes that follow it do not take part in the match.
pub struct DecodeShape {
    pub fixed_mask: u32,
    pub const_word: u32,
    pub fields: &'static [DecodeField],
}

/// The decoding of one instruction: its shapes, most specific first. Only
/// emitted for instructions the generator can invert.
pub struct DecodeSpec {
    /// The constructor of the decoded operation's declared Rust type.
    pub construct: fn(&Context, &[(&'static str, ExprId)]) -> NewOp,
    pub shapes: &'static [DecodeShape],
    /// Every operand the op declares; decoding fills all of them.
    pub attrs: &'static [&'static str],
}

fn register_index(class: RegClassId, value: u64, runs: &[FieldRun]) -> u16 {
    let bits = runs.iter().map(|r| r.op_lo + r.width).max().unwrap_or(0);
    let low = if bits >= 16 {
        u16::MAX
    } else {
        (1 << bits) - 1
    };
    let high = class.registers.first().map_or(0, |r| r & !low);
    if class.registers.iter().all(|r| r & !low == high) {
        high | value as u16
    } else {
        value as u16
    }
}

/// Interprets a [`DecodeSpec`]: matches a shape's fixed bits, rebuilds each
/// operand, and builds the op in `context`.
///
/// How many bytes the instruction occupied is not returned: it is a function of
/// the operands, so a caller walking a byte stream reads it off the built op
/// ([`crate::backend::MachineInstruction::width_bytes`]) — one source for the
/// width, on the encode side.
pub fn decode_with(context: &Context, word: u32, spec: &DecodeSpec) -> Option<OpId> {
    let shape = spec
        .shapes
        .iter()
        .find(|shape| word & shape.fixed_mask == shape.const_word)?;
    let operands: Vec<(&'static str, ExprId)> = shape
        .fields
        .iter()
        .map(|field| {
            let value = gather(word, field.runs);
            let expr = match field.kind {
                DecodeFieldKind::Register(class) => {
                    phys_expr(context, (class, register_index(class, value, field.runs)))
                }
                DecodeFieldKind::Int => context.expr(ExprView::Int(value as i64)),
            };
            (field.attr, expr)
        })
        .collect();
    for declared in spec.attrs {
        if !operands.iter().any(|(name, _)| name == declared) {
            panic!("Missing required operand: {declared}");
        }
    }
    let instance = (spec.construct)(context, &operands);
    Some(instance.insert(context, tir::InsertionPoint::Root).id)
}
