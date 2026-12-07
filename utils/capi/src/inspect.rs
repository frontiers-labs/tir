//! Generic read-only inspection of the IR graph: operations, their operands,
//! results, regions and attributes, plus region/block traversal, value types,
//! and type rendering. Every entity is addressed by its raw `u32` id relative
//! to the context, so this drives any dialect without per-op code.

use std::ffi::c_char;

use tir::{ExprView, RegionId, TypeId, ValueId};

use crate::{TIR_INVALID_ID, into_cstring, op_instance, set_error, with_context};

fn expr_kind_code(ctx: &tir::Context, value: &ExprView) -> i32 {
    match value {
        ExprView::String(_) => 0,
        ExprView::Int(_) => 1,
        ExprView::Bits(_) => 2,
        ExprView::Bool(_) => 5,
        ExprView::List(_) => 6,
        ExprView::Term { .. } if tir::backend::decode_phys_view(ctx, value).is_some() => 8,
        ExprView::Term { .. } | ExprView::Option(_) => 7,
        ExprView::Type(_) => 9,
        ExprView::Block(_) => 10,
        ExprView::Val(_) => 11,
        ExprView::Region(_) => 7,
    }
}

fn meta_value(ctx: &tir::Context, op: u32, i: usize) -> Option<ExprView> {
    let op = op_instance(ctx, op)?;
    match op.meta().get(i) {
        Some(m) => Some(ctx.view().expr(m.value)),
        None => {
            set_error(format!("metadata index {i} out of range"));
            None
        }
    }
}

fn indexed_id(id: Option<u32>, kind: &str, i: usize) -> u32 {
    id.unwrap_or_else(|| {
        set_error(format!("{kind} index {i} out of range"));
        TIR_INVALID_ID
    })
}

/// Name of op `op` as an owned C string, or null on error. Free with `tir_string_free`.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_name(ctx: *const tir::Context, op: u32) -> *mut c_char {
    with_context(ctx, std::ptr::null_mut(), |ctx| {
        op_instance(ctx, op).map_or(std::ptr::null_mut(), |o| into_cstring(o.name().to_string()))
    })
}

/// Dialect of op `op` as an owned C string, or null on error. Free with `tir_string_free`.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_dialect(ctx: *const tir::Context, op: u32) -> *mut c_char {
    with_context(ctx, std::ptr::null_mut(), |ctx| {
        op_instance(ctx, op).map_or(std::ptr::null_mut(), |o| {
            into_cstring(o.dialect().to_string())
        })
    })
}

/// Number of operands of op `op`, or `usize::MAX` on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_num_operands(ctx: *const tir::Context, op: u32) -> usize {
    with_context(ctx, usize::MAX, |ctx| {
        op_instance(ctx, op).map_or(usize::MAX, |o| o.operands().len())
    })
}

/// The `i`-th operand value id of op `op`, or [`TIR_INVALID_ID`] on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_operand(ctx: *const tir::Context, op: u32, i: usize) -> u32 {
    with_context(ctx, TIR_INVALID_ID, |ctx| {
        let Some(op) = op_instance(ctx, op) else {
            return TIR_INVALID_ID;
        };
        indexed_id(op.operands().get(i).map(|v| v.number()), "operand", i)
    })
}

/// Number of results of op `op`, or `usize::MAX` on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_num_results(ctx: *const tir::Context, op: u32) -> usize {
    with_context(ctx, usize::MAX, |ctx| {
        op_instance(ctx, op).map_or(usize::MAX, |o| o.results().len())
    })
}

/// The `i`-th result value id of op `op`, or [`TIR_INVALID_ID`] on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_result(ctx: *const tir::Context, op: u32, i: usize) -> u32 {
    with_context(ctx, TIR_INVALID_ID, |ctx| {
        let Some(op) = op_instance(ctx, op) else {
            return TIR_INVALID_ID;
        };
        indexed_id(op.results().get(i).map(|v| v.number()), "result", i)
    })
}

/// Number of regions of op `op`, or `usize::MAX` on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_num_regions(ctx: *const tir::Context, op: u32) -> usize {
    with_context(ctx, usize::MAX, |ctx| {
        op_instance(ctx, op).map_or(usize::MAX, |o| o.regions().len())
    })
}

/// The `i`-th region id of op `op`, or [`TIR_INVALID_ID`] on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_region(ctx: *const tir::Context, op: u32, i: usize) -> u32 {
    with_context(ctx, TIR_INVALID_ID, |ctx| {
        let Some(op) = op_instance(ctx, op) else {
            return TIR_INVALID_ID;
        };
        indexed_id(op.regions().get(i).map(|r| r.number()), "region", i)
    })
}

/// Type id of value `value`, or [`TIR_INVALID_ID`] on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_value_type(ctx: *const tir::Context, value: u32) -> u32 {
    with_context(ctx, TIR_INVALID_ID, |ctx| {
        let vid = ValueId::from_number(value);
        let view = ctx.view();
        if !view.has_value(vid) {
            set_error(format!("no value with id {value}"));
            return TIR_INVALID_ID;
        }
        view.get_value(vid).ty().number()
    })
}

/// Number of blocks in region `region`, or `usize::MAX` on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_region_num_blocks(ctx: *const tir::Context, region: u32) -> usize {
    with_context(ctx, usize::MAX, |ctx| {
        let rid = RegionId::from_number(region);
        if !ctx.view().has_region(rid) {
            set_error(format!("no region with id {region}"));
            return usize::MAX;
        }
        ctx.get_region(rid).iter().len()
    })
}

/// The `i`-th block id of region `region`, or [`TIR_INVALID_ID`] on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_region_block(ctx: *const tir::Context, region: u32, i: usize) -> u32 {
    with_context(ctx, TIR_INVALID_ID, |ctx| {
        let rid = RegionId::from_number(region);
        if !ctx.view().has_region(rid) {
            set_error(format!("no region with id {region}"));
            return TIR_INVALID_ID;
        }
        match ctx.get_region(rid).iter().nth(i) {
            Some(block) => block.id().number(),
            None => {
                set_error(format!("block index {i} out of range"));
                TIR_INVALID_ID
            }
        }
    })
}

/// Number of operations in block `block`, or `usize::MAX` on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_block_num_ops(ctx: *const tir::Context, block: u32) -> usize {
    with_context(ctx, usize::MAX, |ctx| {
        let bid = tir::BlockId::from_number(block);
        if !ctx.view().has_block(bid) {
            set_error(format!("no block with id {block}"));
            return usize::MAX;
        }
        ctx.get_block(bid).op_ids().len()
    })
}

/// The `i`-th operation id of block `block`, or [`TIR_INVALID_ID`] on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_block_op(ctx: *const tir::Context, block: u32, i: usize) -> u32 {
    with_context(ctx, TIR_INVALID_ID, |ctx| {
        let bid = tir::BlockId::from_number(block);
        if !ctx.view().has_block(bid) {
            set_error(format!("no block with id {block}"));
            return TIR_INVALID_ID;
        }
        match ctx.get_block(bid).op_ids().get(i) {
            Some(op) => op.number(),
            None => {
                set_error(format!("op index {i} out of range"));
                TIR_INVALID_ID
            }
        }
    })
}

/// Number of block arguments of block `block`, or `usize::MAX` on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_block_num_args(ctx: *const tir::Context, block: u32) -> usize {
    with_context(ctx, usize::MAX, |ctx| {
        let bid = tir::BlockId::from_number(block);
        if !ctx.view().has_block(bid) {
            set_error(format!("no block with id {block}"));
            return usize::MAX;
        }
        ctx.get_block(bid).arguments().len()
    })
}

/// The `i`-th block-argument value id of block `block`, or [`TIR_INVALID_ID`] on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_block_arg(ctx: *const tir::Context, block: u32, i: usize) -> u32 {
    with_context(ctx, TIR_INVALID_ID, |ctx| {
        let bid = tir::BlockId::from_number(block);
        if !ctx.view().has_block(bid) {
            set_error(format!("no block with id {block}"));
            return TIR_INVALID_ID;
        }
        match ctx.get_block(bid).arguments().get(i) {
            Some(arg) => arg.id().number(),
            None => {
                set_error(format!("block argument index {i} out of range"));
                TIR_INVALID_ID
            }
        }
    })
}

/// Render type `ty` to an owned C string, or null on error. Free with `tir_string_free`.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_type_to_string(ctx: *const tir::Context, ty: u32) -> *mut c_char {
    with_context(ctx, std::ptr::null_mut(), |ctx| {
        into_cstring(ctx.registry().type_to_string(TypeId::from_number(ty)))
    })
}

/// Number of metadata entries of op `op`, or `usize::MAX` on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_num_attributes(ctx: *const tir::Context, op: u32) -> usize {
    with_context(ctx, usize::MAX, |ctx| {
        op_instance(ctx, op).map_or(usize::MAX, |o| o.meta().len())
    })
}

/// Name of the `i`-th metadata entry of op `op` as an owned C string, or null on
/// error. Free with `tir_string_free`.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_attribute_name(
    ctx: *const tir::Context,
    op: u32,
    i: usize,
) -> *mut c_char {
    with_context(ctx, std::ptr::null_mut(), |ctx| {
        let Some(op) = op_instance(ctx, op) else {
            return std::ptr::null_mut();
        };
        match op.meta().get(i) {
            Some(m) => into_cstring(ctx.resolve(m.name)),
            None => {
                set_error(format!("metadata index {i} out of range"));
                std::ptr::null_mut()
            }
        }
    })
}

/// Kind code of the `i`-th metadata entry of op `op` (see the `TIR_ATTR_*` macros),
/// or `-1` on error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_attribute_kind(ctx: *const tir::Context, op: u32, i: usize) -> i32 {
    with_context(ctx, -1, |ctx| {
        meta_value(ctx, op, i).map_or(-1, |v| expr_kind_code(ctx, &v))
    })
}

unsafe fn read_meta_scalar<T>(
    ctx: *const tir::Context,
    op: u32,
    i: usize,
    out: *mut T,
    err: &'static str,
    extract: impl FnOnce(ExprView) -> Option<T>,
) -> bool {
    with_context(ctx, false, |ctx| match meta_value(ctx, op, i) {
        Some(v) => match extract(v) {
            Some(val) if !out.is_null() => {
                unsafe { *out = val };
                true
            }
            _ => {
                set_error(err);
                false
            }
        },
        None => false,
    })
}

fn as_i64(v: ExprView) -> Option<i64> {
    match v {
        ExprView::Int(n) => Some(n),
        _ => None,
    }
}

fn as_bool(v: ExprView) -> Option<bool> {
    match v {
        ExprView::Bool(b) => Some(b),
        _ => None,
    }
}

/// Read a signed-int metadata entry into `*out`. Returns false on kind mismatch or error.
///
/// # Safety
/// `ctx` must be a valid context handle; `out` must be null or a writable `int64_t`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_attribute_int(
    ctx: *const tir::Context,
    op: u32,
    i: usize,
    out: *mut i64,
) -> bool {
    unsafe { read_meta_scalar(ctx, op, i, out, "metadata is not a signed integer", as_i64) }
}

/// Read an unsigned-int metadata entry into `*out`. Returns false on kind mismatch or error.
///
/// # Safety
/// `ctx` must be a valid context handle; `out` must be null or a writable `uint64_t`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_attribute_uint(
    ctx: *const tir::Context,
    op: u32,
    i: usize,
    out: *mut u64,
) -> bool {
    unsafe {
        read_meta_scalar(
            ctx,
            op,
            i,
            out,
            "metadata is not an unsigned integer",
            |v| match v {
                ExprView::Bits(b) => Some(b.to_u64()),
                ExprView::Int(n) if n >= 0 => Some(n as u64),
                _ => None,
            },
        )
    }
}

/// Read a floating-point metadata entry into `*out`. Returns false on kind mismatch or error.
///
/// # Safety
/// `ctx` must be a valid context handle; `out` must be null or a writable `double`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_attribute_float(
    ctx: *const tir::Context,
    op: u32,
    i: usize,
    out: *mut f64,
) -> bool {
    unsafe {
        read_meta_scalar(ctx, op, i, out, "metadata is not a float", |v| match v {
            ExprView::Bits(b) => Some(if b.width() == 32 {
                f64::from(f32::from_bits(b.to_u64() as u32))
            } else {
                f64::from_bits(b.to_u64())
            }),
            _ => None,
        })
    }
}

/// Read a boolean metadata entry into `*out`. Returns false on kind mismatch or error.
///
/// # Safety
/// `ctx` must be a valid context handle; `out` must be null or a writable `bool`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_attribute_bool(
    ctx: *const tir::Context,
    op: u32,
    i: usize,
    out: *mut bool,
) -> bool {
    unsafe { read_meta_scalar(ctx, op, i, out, "metadata is not a bool", as_bool) }
}

/// Value of a string metadata entry as an owned C string, or null on kind mismatch or
/// error. Free with `tir_string_free`.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_attribute_string(
    ctx: *const tir::Context,
    op: u32,
    i: usize,
) -> *mut c_char {
    with_context(ctx, std::ptr::null_mut(), |ctx| {
        match meta_value(ctx, op, i) {
            Some(ExprView::String(s)) => into_cstring(ctx.resolve(s)),
            Some(_) => {
                set_error("metadata is not a string");
                std::ptr::null_mut()
            }
            None => std::ptr::null_mut(),
        }
    })
}

/// Type id of a type metadata entry, or [`TIR_INVALID_ID`] on kind mismatch or error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_attribute_type(ctx: *const tir::Context, op: u32, i: usize) -> u32 {
    with_context(ctx, TIR_INVALID_ID, |ctx| match meta_value(ctx, op, i) {
        Some(ExprView::Type(t)) => t.number(),
        Some(_) => {
            set_error("metadata is not a type");
            TIR_INVALID_ID
        }
        None => TIR_INVALID_ID,
    })
}

/// Block id of a block-reference metadata entry, or [`TIR_INVALID_ID`] on kind
/// mismatch or error.
///
/// # Safety
/// `ctx` must be a valid context handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tir_op_attribute_block(
    ctx: *const tir::Context,
    op: u32,
    i: usize,
) -> u32 {
    with_context(ctx, TIR_INVALID_ID, |ctx| match meta_value(ctx, op, i) {
        Some(ExprView::Block(b)) => b.number(),
        Some(_) => {
            set_error("metadata is not a block reference");
            TIR_INVALID_ID
        }
        None => TIR_INVALID_ID,
    })
}
