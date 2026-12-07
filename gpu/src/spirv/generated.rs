// Generated from SPIR-V compute op table.
#![allow(non_snake_case)]

use tir::{ExprView, NativeIdentity, OpId, Operation, TypeId, ValueId};

include!(concat!(env!("OUT_DIR"), "/spirv_generated.rs"));

type GeneratedOp = (u16, fn() -> NativeIdentity, usize);

/// Every generated op: its SPIR-V opcode, its typed op identity, and
/// how many id operands follow the result type and result id.
static GENERATED: &[GeneratedOp] = &[
    (60, <ImageTexelPointerOp as Operation>::native_identity, 3),
    (
        69,
        <GenericPtrMemSemanticsOp as Operation>::native_identity,
        1,
    ),
    (
        77,
        <VectorExtractDynamicOp as Operation>::native_identity,
        2,
    ),
    (78, <VectorInsertDynamicOp as Operation>::native_identity, 3),
    (83, <CopyObjectOp as Operation>::native_identity, 1),
    (84, <TransposeOp as Operation>::native_identity, 1),
    (109, <ConvertFToUOp as Operation>::native_identity, 1),
    (110, <ConvertFToSOp as Operation>::native_identity, 1),
    (111, <ConvertSToFOp as Operation>::native_identity, 1),
    (112, <ConvertUToFOp as Operation>::native_identity, 1),
    (113, <UConvertOp as Operation>::native_identity, 1),
    (114, <SConvertOp as Operation>::native_identity, 1),
    (115, <FConvertOp as Operation>::native_identity, 1),
    (116, <QuantizeToF16Op as Operation>::native_identity, 1),
    (117, <ConvertPtrToUOp as Operation>::native_identity, 1),
    (118, <SatConvertSToUOp as Operation>::native_identity, 1),
    (119, <SatConvertUToSOp as Operation>::native_identity, 1),
    (120, <ConvertUToPtrOp as Operation>::native_identity, 1),
    (121, <PtrCastToGenericOp as Operation>::native_identity, 1),
    (122, <GenericCastToPtrOp as Operation>::native_identity, 1),
    (124, <BitcastOp as Operation>::native_identity, 1),
    (126, <SNegateOp as Operation>::native_identity, 1),
    (127, <FNegateOp as Operation>::native_identity, 1),
    (128, <IAddOp as Operation>::native_identity, 2),
    (129, <FAddOp as Operation>::native_identity, 2),
    (130, <ISubOp as Operation>::native_identity, 2),
    (131, <FSubOp as Operation>::native_identity, 2),
    (132, <IMulOp as Operation>::native_identity, 2),
    (133, <FMulOp as Operation>::native_identity, 2),
    (134, <UDivOp as Operation>::native_identity, 2),
    (135, <SDivOp as Operation>::native_identity, 2),
    (136, <FDivOp as Operation>::native_identity, 2),
    (137, <UModOp as Operation>::native_identity, 2),
    (138, <SRemOp as Operation>::native_identity, 2),
    (139, <SModOp as Operation>::native_identity, 2),
    (140, <FRemOp as Operation>::native_identity, 2),
    (141, <FModOp as Operation>::native_identity, 2),
    (142, <VectorTimesScalarOp as Operation>::native_identity, 2),
    (143, <MatrixTimesScalarOp as Operation>::native_identity, 2),
    (144, <VectorTimesMatrixOp as Operation>::native_identity, 2),
    (145, <MatrixTimesVectorOp as Operation>::native_identity, 2),
    (146, <MatrixTimesMatrixOp as Operation>::native_identity, 2),
    (147, <OuterProductOp as Operation>::native_identity, 2),
    (148, <DotOp as Operation>::native_identity, 2),
    (149, <IAddCarryOp as Operation>::native_identity, 2),
    (150, <ISubBorrowOp as Operation>::native_identity, 2),
    (151, <UMulExtendedOp as Operation>::native_identity, 2),
    (152, <SMulExtendedOp as Operation>::native_identity, 2),
    (154, <AnyOp as Operation>::native_identity, 1),
    (155, <AllOp as Operation>::native_identity, 1),
    (156, <IsNanOp as Operation>::native_identity, 1),
    (157, <IsInfOp as Operation>::native_identity, 1),
    (158, <IsFiniteOp as Operation>::native_identity, 1),
    (159, <IsNormalOp as Operation>::native_identity, 1),
    (160, <SignBitSetOp as Operation>::native_identity, 1),
    (161, <LessOrGreaterOp as Operation>::native_identity, 2),
    (162, <OrderedOp as Operation>::native_identity, 2),
    (163, <UnorderedOp as Operation>::native_identity, 2),
    (164, <LogicalEqualOp as Operation>::native_identity, 2),
    (165, <LogicalNotEqualOp as Operation>::native_identity, 2),
    (166, <LogicalOrOp as Operation>::native_identity, 2),
    (167, <LogicalAndOp as Operation>::native_identity, 2),
    (168, <LogicalNotOp as Operation>::native_identity, 1),
    (169, <SelectOp as Operation>::native_identity, 3),
    (170, <IEqualOp as Operation>::native_identity, 2),
    (171, <INotEqualOp as Operation>::native_identity, 2),
    (172, <UGreaterThanOp as Operation>::native_identity, 2),
    (173, <SGreaterThanOp as Operation>::native_identity, 2),
    (174, <UGreaterThanEqualOp as Operation>::native_identity, 2),
    (175, <SGreaterThanEqualOp as Operation>::native_identity, 2),
    (176, <ULessThanOp as Operation>::native_identity, 2),
    (177, <SLessThanOp as Operation>::native_identity, 2),
    (178, <ULessThanEqualOp as Operation>::native_identity, 2),
    (179, <SLessThanEqualOp as Operation>::native_identity, 2),
    (180, <FOrdEqualOp as Operation>::native_identity, 2),
    (181, <FUnordEqualOp as Operation>::native_identity, 2),
    (182, <FOrdNotEqualOp as Operation>::native_identity, 2),
    (183, <FUnordNotEqualOp as Operation>::native_identity, 2),
    (184, <FOrdLessThanOp as Operation>::native_identity, 2),
    (185, <FUnordLessThanOp as Operation>::native_identity, 2),
    (186, <FOrdGreaterThanOp as Operation>::native_identity, 2),
    (187, <FUnordGreaterThanOp as Operation>::native_identity, 2),
    (188, <FOrdLessThanEqualOp as Operation>::native_identity, 2),
    (
        189,
        <FUnordLessThanEqualOp as Operation>::native_identity,
        2,
    ),
    (
        190,
        <FOrdGreaterThanEqualOp as Operation>::native_identity,
        2,
    ),
    (
        191,
        <FUnordGreaterThanEqualOp as Operation>::native_identity,
        2,
    ),
    (194, <ShiftRightLogicalOp as Operation>::native_identity, 2),
    (
        195,
        <ShiftRightArithmeticOp as Operation>::native_identity,
        2,
    ),
    (196, <ShiftLeftLogicalOp as Operation>::native_identity, 2),
    (197, <BitwiseOrOp as Operation>::native_identity, 2),
    (198, <BitwiseXorOp as Operation>::native_identity, 2),
    (199, <BitwiseAndOp as Operation>::native_identity, 2),
    (200, <NotOp as Operation>::native_identity, 1),
    (201, <BitFieldInsertOp as Operation>::native_identity, 4),
    (202, <BitFieldSExtractOp as Operation>::native_identity, 3),
    (203, <BitFieldUExtractOp as Operation>::native_identity, 3),
    (204, <BitReverseOp as Operation>::native_identity, 1),
    (205, <BitCountOp as Operation>::native_identity, 1),
    (227, <AtomicLoadOp as Operation>::native_identity, 3),
    (229, <AtomicExchangeOp as Operation>::native_identity, 4),
    (
        230,
        <AtomicCompareExchangeOp as Operation>::native_identity,
        6,
    ),
    (
        231,
        <AtomicCompareExchangeWeakOp as Operation>::native_identity,
        6,
    ),
    (232, <AtomicIIncrementOp as Operation>::native_identity, 3),
    (233, <AtomicIDecrementOp as Operation>::native_identity, 3),
    (234, <AtomicIAddOp as Operation>::native_identity, 4),
    (235, <AtomicISubOp as Operation>::native_identity, 4),
    (236, <AtomicSMinOp as Operation>::native_identity, 4),
    (237, <AtomicUMinOp as Operation>::native_identity, 4),
    (238, <AtomicSMaxOp as Operation>::native_identity, 4),
    (239, <AtomicUMaxOp as Operation>::native_identity, 4),
    (240, <AtomicAndOp as Operation>::native_identity, 4),
    (241, <AtomicOrOp as Operation>::native_identity, 4),
    (242, <AtomicXorOp as Operation>::native_identity, 4),
    (
        318,
        <AtomicFlagTestAndSetOp as Operation>::native_identity,
        3,
    ),
    (400, <CopyLogicalOp as Operation>::native_identity, 1),
    (401, <PtrEqualOp as Operation>::native_identity, 2),
    (402, <PtrNotEqualOp as Operation>::native_identity, 2),
    (403, <PtrDiffOp as Operation>::native_identity, 2),
];

pub(crate) fn build_generated(
    context: &tir::Context,
    opcode: u16,
    operands: &[ValueId],
    result_type: TypeId,
    insertion: tir::InsertionPoint,
) -> Option<(OpId, ValueId)> {
    let &(_, kind, arity) = GENERATED.iter().find(|&&(code, _, _)| code == opcode)?;
    if operands.len() != arity {
        return None;
    }
    let result = context.builder().create_value(result_type, None).id();
    let exprs = operands
        .iter()
        .map(|&v| context.expr(ExprView::Val(v)))
        .collect();
    let instance = tir::NewOp::from_declaration(kind(), exprs, vec![result], vec![]);
    let op = instance.insert(context, insertion);
    Some((op.id, result))
}
