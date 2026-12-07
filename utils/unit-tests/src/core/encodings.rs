//! Table-driven instruction encoding, patching and decoding.

use tir::backend::binary::{
    decode_with, encode_with, encoded_width, patch_with, BinaryEmitError, CmpOp, DecodeField,
    DecodeFieldKind, DecodeShape, DecodeSpec, EncodeField, EncodeShape, EncodeSpec, EncodedInst,
    FieldRun, FixupTarget, Guard, PatchField,
};
use tir::backend::regalloc::{RegClassId, RegClassInfo};
use tir::backend::{decode_phys_view, phys_expr, RegAssignment, RegClassType};
use tir::{Context, ExprId, ExprView, InsertionPoint, MetaEntry, NewOp, OpHandle, Operation};

use super::fixtures::{ops, r, reg_class};

enum TestField {
    Phys(u16),
    Int(i64),
    Str(&'static str),
}

fn test_context() -> Context {
    let context = Context::with_default_dialects();
    {
        let mut reg = context.registry_mut();
        reg.register_reg_classes(&super::fixtures::R_CLASSES);
        reg.register_reg_classes(&NARROW_CLASSES);
    }
    context
}

fn field_expr(context: &Context, value: TestField) -> ExprId {
    match value {
        TestField::Phys(index) => phys_expr(context, (r(), index)),
        TestField::Int(v) => context.expr(ExprView::Int(v)),
        TestField::Str(s) => context.expr(ExprView::String(context.intern(s))),
    }
}

const fn run(op_lo: u16, word_lo: u16, width: u16) -> FieldRun {
    FieldRun {
        op_lo,
        word_lo,
        width,
    }
}

const fn field(attr: &'static str, runs: &'static [FieldRun]) -> EncodeField {
    EncodeField {
        attr,
        int_range: None,
        align_mask: 0,
        nonzero: false,
        runs,
    }
}

const fn imm(
    attr: &'static str,
    int_range: (i64, i64, u64),
    runs: &'static [FieldRun],
) -> EncodeField {
    EncodeField {
        attr,
        int_range: Some(int_range),
        ..field(attr, runs)
    }
}

const fn patch(attr: &'static str, range: (i64, i64), runs: &'static [FieldRun]) -> PatchField {
    PatchField {
        attr,
        range: Some(range),
        dropped_mask: 0,
        nonzero: false,
        runs,
    }
}

const fn decoded(
    attr: &'static str,
    kind: DecodeFieldKind,
    runs: &'static [FieldRun],
) -> DecodeField {
    DecodeField { attr, kind, runs }
}

fn enc(op: &OpHandle, spec: &EncodeSpec) -> Result<EncodedInst, BinaryEmitError> {
    encode_with(op, spec, &RegAssignment::default())
}

fn op_with(fields: Vec<(&str, TestField)>) -> (Context, tir::OpHandle) {
    let context = test_context();
    let handle = build(&context, fields, Vec::new());
    (context, handle)
}

fn build(
    context: &Context,
    fields: Vec<(&str, TestField)>,
    results: Vec<tir::ValueId>,
) -> tir::OpHandle {
    let meta = fields
        .into_iter()
        .map(|(name, value)| MetaEntry {
            name: context.intern(name),
            value: field_expr(context, value),
        })
        .collect();
    let instance = NewOp::new::<ops::AddTestOp>(vec![], results, meta);
    instance.insert(context, InsertionPoint::Root)
}

// `lui rd, imm`: 55 | rd << 7 | (imm & 0xFFFFF) << 12
const LUI: EncodeSpec = EncodeSpec {
    width_bytes: (4, 4),
    shapes: &[EncodeShape {
        guard: Guard::True,
        const_word: 55,
        width_bytes: 4,
        fields: &[
            field("rd", &[run(0, 7, 5)]),
            imm("imm", (-524288, 1048576, 1048576), &[run(0, 12, 20)]),
        ],
        patch: &[patch("imm", (-524288, 524288), &[run(0, 12, 20)])],
    }],
};

#[test]
fn encode_scatters_register_and_immediate() {
    let (_context, op) = op_with(vec![
        ("rd", TestField::Phys(5)),
        ("imm", TestField::Int(0x12345)),
    ]);
    let encoded = enc(&op, &LUI).unwrap();
    assert_eq!(
        encoded.bytes,
        (55u32 | (5 << 7) | (0x12345 << 12)).to_le_bytes()
    );
    assert!(encoded.fixups.is_empty());
}

#[test]
fn encode_rejects_out_of_range_and_unallocated() {
    let (_context, op) = op_with(vec![
        ("rd", TestField::Phys(5)),
        ("imm", TestField::Int(1048576)),
    ]);
    assert!(enc(&op, &LUI).is_err());

    // SSA register results cannot be encoded directly.
    let context = test_context();
    let ty = RegClassType::new(&context, r());
    let unplaced = context.builder().create_value(ty, None).id();
    let op = build(&context, vec![("imm", TestField::Int(1))], vec![unplaced]);
    assert!(enc(&op, &LUI).is_err());

    let (_context, op) = op_with(vec![("rd", TestField::Phys(5)), ("imm", TestField::Int(1))]);
    let encoded = enc(&op, &LUI).expect("assembly encodes");
    assert_eq!(encoded.bytes, (55u32 | (5 << 7) | (1 << 12)).to_le_bytes());
}

// `c.addi4spn rd', sp, nzuimm`: the field holds `imm[9:2]`, so the operand is
// a nonzero multiple of four.
const ADDI4SPN: EncodeSpec = EncodeSpec {
    width_bytes: (2, 2),
    shapes: &[EncodeShape {
        guard: Guard::True,
        const_word: 0,
        width_bytes: 2,
        fields: &[
            field("rd", &[run(0, 2, 3)]),
            EncodeField {
                align_mask: 3,
                nonzero: true,
                ..imm("imm", (-512, 1024, 1024), &[run(2, 5, 8)])
            },
        ],
        patch: &[],
    }],
};

#[test]
fn encode_rejects_values_the_operand_constraints_exclude() {
    let (_context, op) = op_with(vec![("rd", TestField::Phys(1)), ("imm", TestField::Int(6))]);
    assert!(enc(&op, &ADDI4SPN).is_err());

    let (_context, op) = op_with(vec![("rd", TestField::Phys(1)), ("imm", TestField::Int(0))]);
    assert!(enc(&op, &ADDI4SPN).is_err());

    let (_context, op) = op_with(vec![("rd", TestField::Phys(1)), ("imm", TestField::Int(8))]);
    let encoded = enc(&op, &ADDI4SPN).expect("encodes");
    assert_eq!(encoded.bytes, ((1u16 << 2) | (2 << 5)).to_le_bytes());
}

#[test]
fn encode_leaves_symbol_operand_as_fixup() {
    let (_context, op) = op_with(vec![
        ("rd", TestField::Phys(5)),
        ("imm", TestField::Str("g")),
    ]);
    let encoded = enc(&op, &LUI).unwrap();
    assert_eq!(encoded.bytes, (55u32 | (5 << 7)).to_le_bytes());
    assert_eq!(encoded.fixups.len(), 1);
    assert_eq!(
        encoded.fixups[0].target,
        FixupTarget::Symbol("g".to_string())
    );
    assert_eq!(encoded.fixups[0].patch.attr, "imm");
}

// `mov rd, rs`: an x86-shaped two-shape encoding. Either register index above
// seven needs a REX prefix byte, which the other shape does not spell.
const MOV_RR: EncodeSpec = EncodeSpec {
    width_bytes: (2, 3),
    shapes: &[
        EncodeShape {
            guard: Guard::Or(&[
                Guard::Bit { op: "rd", bit: 3 },
                Guard::Bit { op: "rs", bit: 3 },
            ]),
            const_word: 0x40 | (0x8b << 8) | (0xc0 << 16),
            width_bytes: 3,
            fields: &[
                field("rd", &[run(3, 2, 1), run(0, 19, 3)]),
                field("rs", &[run(3, 0, 1), run(0, 16, 3)]),
            ],
            patch: &[],
        },
        EncodeShape {
            guard: Guard::True,
            const_word: 0x8b | (0xc0 << 8),
            width_bytes: 2,
            fields: &[field("rd", &[run(0, 11, 3)]), field("rs", &[run(0, 8, 3)])],
            patch: &[],
        },
    ],
};

#[test]
fn encode_picks_the_shape_a_register_index_selects() {
    let (_context, op) = op_with(vec![("rd", TestField::Phys(1)), ("rs", TestField::Phys(2))]);
    let encoded = enc(&op, &MOV_RR).expect("encodes");
    assert_eq!(encoded.bytes, vec![0x8b, 0xc0 | (1 << 3) | 2]);

    let (_context, op) = op_with(vec![("rd", TestField::Phys(9)), ("rs", TestField::Phys(2))]);
    let encoded = enc(&op, &MOV_RR).expect("encodes");
    assert_eq!(encoded.bytes, vec![0x44, 0x8b, 0xc0 | (1 << 3) | 2]);
}

// `add rd, imm`: the immediate is one byte when it fits signed and is not
// zero, four when it does not — the shape of an x86 group-1 immediate, whose
// guard reads the operand twice.
const SMALL_IMM: Guard = Guard::And(&[
    Guard::SignedFits {
        op: "imm",
        width: 32,
        bits: 8,
    },
    Guard::Cmp {
        op: "imm",
        width: 32,
        cmp_width: 64,
        cmp: CmpOp::Ne,
        value: 0,
    },
]);

const ADD_IMM: EncodeSpec = EncodeSpec {
    width_bytes: (3, 6),
    shapes: &[
        EncodeShape {
            guard: SMALL_IMM,
            const_word: 0x83 | (0xc0 << 8),
            width_bytes: 3,
            fields: &[
                field("rd", &[run(0, 8, 3)]),
                imm("imm", (-128, 256, 256), &[run(0, 16, 8)]),
            ],
            patch: &[patch("imm", (-128, 128), &[run(0, 16, 8)])],
        },
        EncodeShape {
            guard: Guard::Not(&SMALL_IMM),
            const_word: 0x81 | (0xc0 << 8),
            width_bytes: 6,
            fields: &[
                field("rd", &[run(0, 8, 3)]),
                imm(
                    "imm",
                    (-2147483648, 4294967296, 4294967296),
                    &[run(0, 16, 32)],
                ),
            ],
            patch: &[patch("imm", (-2147483648, 2147483648), &[run(0, 16, 32)])],
        },
    ],
};

#[test]
fn encode_picks_the_shape_an_immediate_fits() {
    let (_context, op) = op_with(vec![("rd", TestField::Phys(1)), ("imm", TestField::Int(5))]);
    let encoded = enc(&op, &ADD_IMM).expect("encodes");
    assert_eq!(encoded.bytes, vec![0x83, 0xc1, 5]);

    let (_context, op) = op_with(vec![
        ("rd", TestField::Phys(1)),
        ("imm", TestField::Int(1000)),
    ]);
    let encoded = enc(&op, &ADD_IMM).expect("encodes");
    assert_eq!(encoded.bytes, vec![0x81, 0xc1, 0xe8, 0x03, 0, 0]);
}

#[test]
fn encode_gives_a_fixup_the_widest_shape_and_its_patch() {
    // The narrow shape asks two questions about the immediate: whether it fits
    // and whether it is zero. A symbol answers "does not fit" and leaves the
    // rest unknown, which is enough to reject that shape and take the widest.
    let (_context, op) = op_with(vec![
        ("rd", TestField::Phys(1)),
        ("imm", TestField::Str("g")),
    ]);
    let mut encoded = enc(&op, &ADD_IMM).expect("encodes");
    assert_eq!(encoded.bytes, vec![0x81, 0xc1, 0, 0, 0, 0]);

    // The patch the fixup carries is the chosen shape's, so the resolved value
    // lands in that shape's immediate field.
    let fixup = &encoded.fixups[0];
    assert!(patch_with(&mut encoded.bytes, 1000, fixup.patch).is_some());
    assert_eq!(encoded.bytes, vec![0x81, 0xc1, 0xe8, 0x03, 0, 0]);
}

#[test]
fn encoded_width_is_the_selected_shapes_width() {
    let (_context, op) = op_with(vec![("rd", TestField::Phys(1)), ("rs", TestField::Phys(2))]);
    assert_eq!(encoded_width(&op, &MOV_RR, &RegAssignment::default()), 2);

    let (_context, op) = op_with(vec![("rd", TestField::Phys(9)), ("rs", TestField::Phys(2))]);
    assert_eq!(encoded_width(&op, &MOV_RR, &RegAssignment::default()), 3);
}

// `test rd, imm`: the shape is chosen by a test over the immediate's bit
// pattern, which is what an assembler may spell either signed or unsigned. The
// widths are the ones the generator emits for `imm >= 128` over a `bits<8>`
// operand: the operand is eight bits, and a decimal literal makes the
// comparison itself 64-bit.
const TEST_IMM: EncodeSpec = EncodeSpec {
    width_bytes: (2, 2),
    shapes: &[
        EncodeShape {
            guard: Guard::Cmp {
                op: "imm",
                width: 8,
                cmp_width: 64,
                cmp: CmpOp::Ge,
                value: 128,
            },
            const_word: 0x01,
            width_bytes: 2,
            fields: &[imm("imm", (-128, 256, 256), &[run(0, 8, 8)])],
            patch: &[],
        },
        EncodeShape {
            guard: Guard::Not(&Guard::Cmp {
                op: "imm",
                width: 8,
                cmp_width: 64,
                cmp: CmpOp::Ge,
                value: 128,
            }),
            const_word: 0x02,
            width_bytes: 2,
            fields: &[],
            patch: &[],
        },
    ],
};

#[test]
fn a_guard_reads_the_operands_bit_pattern_not_its_spelling() {
    // -1 and 255 are one `bits<8>` pattern, so they choose the same shape —
    // the one the pattern, read as the encoding holds it, satisfies.
    let (_context, op) = op_with(vec![("imm", TestField::Int(-1))]);
    let signed = enc(&op, &TEST_IMM).expect("encodes");
    let (_context, op) = op_with(vec![("imm", TestField::Int(255))]);
    let unsigned = enc(&op, &TEST_IMM).expect("encodes");
    assert_eq!(signed.bytes, vec![0x01, 0xff]);
    assert_eq!(signed.bytes, unsigned.bytes);

    let (_context, op) = op_with(vec![("imm", TestField::Int(7))]);
    let small = enc(&op, &TEST_IMM).expect("encodes");
    assert_eq!(small.bytes, vec![0x02, 0x00]);
}

#[test]
fn a_guard_over_an_unresolved_operand_selects_no_shape() {
    // The symbol's value decides the shape, and it is not known yet: refusing
    // to encode is the only honest answer.
    let (_context, op) = op_with(vec![("imm", TestField::Str("g"))]);
    assert!(enc(&op, &TEST_IMM).is_err());
}

// `beq rs1, rs2, imm`: 99 | 0 << 12 | rs1 << 15 | rs2 << 20, imm scattered.
const BEQ_PATCH: PatchField = PatchField {
    dropped_mask: 1,
    ..patch(
        "imm",
        (-4096, 4096),
        &[run(11, 7, 1), run(1, 8, 4), run(5, 25, 6), run(12, 31, 1)],
    )
};

fn gather(word: u32, runs: &[FieldRun]) -> u64 {
    let mut value = 0u64;
    for run in runs {
        let bits = u64::from((word >> run.word_lo) & ((1 << run.width) - 1));
        value |= bits << run.op_lo;
    }
    value
}

#[test]
fn patch_scatters_resolved_value() {
    let mut bytes = 99u32.to_le_bytes();
    assert!(patch_with(&mut bytes, 16, &BEQ_PATCH).is_some());
    let word = u32::from_le_bytes(bytes);
    assert_eq!(word & 28799, 99, "fixed bits untouched");
    assert_eq!(gather(word & !28799, BEQ_PATCH.runs), 16);
}

#[test]
fn patch_rejects_unrepresentable_values() {
    let mut bytes = 99u32.to_le_bytes();
    assert!(patch_with(&mut bytes, 4096, &BEQ_PATCH).is_none());
    assert!(patch_with(&mut bytes, 15, &BEQ_PATCH).is_none());
    // A buffer too short for the runs would drop the high bits of the value.
    assert!(patch_with(&mut bytes[..2], 16, &BEQ_PATCH).is_none());
}

fn decoded_op<T: Operation>(context: &Context, named: &[(&'static str, ExprId)]) -> NewOp {
    tir::operation::new_op_from_named::<T>(context, named)
}

const BEQ_DECODE: DecodeSpec = DecodeSpec {
    construct: decoded_op::<ops::BeqDecodeOp>,
    attrs: &["rs1", "imm"],
    shapes: &[DecodeShape {
        fixed_mask: 28799,
        const_word: 99,
        fields: &[
            decoded("rs1", DecodeFieldKind::Register(r()), &[run(0, 15, 5)]),
            decoded("imm", DecodeFieldKind::Int, BEQ_PATCH.runs),
        ],
    }],
};

#[test]
fn decode_matches_and_gathers() {
    let context = test_context();
    let word = 99u32 | (5 << 15) | (1 << 8); // rs1 = 5, imm bit1 set
    let id = decode_with(&context, word, &BEQ_DECODE).expect("decodes");
    let op = context.get_op(id);
    assert_eq!(op.dialect().as_str(), "test");
    assert_eq!(op.name().as_str(), "beq");
    assert_eq!(
        op.field_view("rs1")
            .and_then(|v| decode_phys_view(&context, &v)),
        Some((r(), 5))
    );
    assert_eq!(op.field_view("imm"), Some(ExprView::Int(2)));

    assert!(decode_with(&context, word | 1 << 14, &BEQ_DECODE).is_none());
}

// `c.mv rd, rs`: a two-byte shape, matched out of the same 32-bit fetch window
// as any wider instruction.
const CMV_DECODE: DecodeSpec = DecodeSpec {
    construct: decoded_op::<ops::CmvDecodeOp>,
    attrs: &["rd", "rs"],
    shapes: &[DecodeShape {
        fixed_mask: 0xf003,
        const_word: 0x8002,
        fields: &[
            decoded("rd", DecodeFieldKind::Register(r()), &[run(0, 7, 5)]),
            decoded("rs", DecodeFieldKind::Register(r()), &[run(0, 2, 5)]),
        ],
    }],
};

#[test]
fn decode_matches_a_two_byte_shape_in_the_fetch_window() {
    let context = test_context();
    // The high half of the word belongs to the next instruction and must not
    // take part in the match.
    let word = 0x8002u32 | (5 << 7) | (2 << 2) | (0xdead << 16);
    let id = decode_with(&context, word, &CMV_DECODE).expect("decodes");
    let op = context.get_op(id);
    assert_eq!(op.name().as_str(), "cmv");
    assert_eq!(
        op.field_view("rd")
            .and_then(|v| decode_phys_view(&context, &v)),
        Some((r(), 5))
    );
    assert_eq!(
        op.field_view("rs")
            .and_then(|v| decode_phys_view(&context, &v)),
        Some((r(), 2))
    );
}

static NARROW_CLASSES: [RegClassInfo; 2] = [
    reg_class("RC", "R", &[8, 9, 10, 11, 12, 13, 14, 15], 1, 0, false),
    reg_class(
        "Rholey",
        "R",
        &[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
        1,
        0,
        false,
    ),
];

/// A three-bit field of a class spanning `x8..x15`, like RVC `GPRC`, and one
/// of a class with members on both sides of the field, like x86 `GPRaddrIndex`.
const NARROW_DECODE: DecodeSpec = DecodeSpec {
    construct: decoded_op::<ops::NarrowDecodeOp>,
    attrs: &["rc", "rh"],
    shapes: &[DecodeShape {
        fixed_mask: 0,
        const_word: 0,
        fields: &[
            decoded(
                "rc",
                DecodeFieldKind::Register(RegClassId::new(&NARROW_CLASSES[0])),
                &[run(0, 0, 3)],
            ),
            decoded(
                "rh",
                DecodeFieldKind::Register(RegClassId::new(&NARROW_CLASSES[1])),
                &[run(0, 3, 3)],
            ),
        ],
    }],
};

#[test]
fn decode_completes_a_narrow_register_field_from_its_class() {
    let context = test_context();
    let op = context.get_op(decode_with(&context, 1 | 4 << 3, &NARROW_DECODE).expect("decodes"));
    assert_eq!(
        op.field_view("rc")
            .and_then(|v| decode_phys_view(&context, &v)),
        Some((RegClassId::new(&NARROW_CLASSES[0]), 9))
    );
    assert_eq!(
        op.field_view("rh")
            .and_then(|v| decode_phys_view(&context, &v)),
        Some((RegClassId::new(&NARROW_CLASSES[1]), 4))
    );
}
