use std::{
    hash::{Hash, Hasher},
    sync::Arc,
};

use tir_egglog::{BaseValue, Value};

use super::Context;
use crate::attributes::AttributeValue;

#[derive(Clone, Debug)]
struct Payload {
    key: Key,
    value: Arc<AttributeValue>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Key {
    Native(u32),
    Integer {
        width: u64,
        bits: tir_egglog::sort::BigInt,
    },
    Predicate(crate::attributes::Predicate),
    Segments(Vec<u64>),
}

impl PartialEq for Payload {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl Eq for Payload {}

impl Hash for Payload {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key.hash(state);
    }
}

impl BaseValue for Payload {}

pub(super) fn encode_id(context: &Context, value: AttributeValue) -> i64 {
    let id = context.mint();
    let engine = context.engine();
    let db = engine.database();
    let payload = db.base(Payload {
        key: Key::Native(id),
        value: Arc::new(value),
    });
    i64::from(payload.raw())
}

pub(super) fn encode(context: &Context, value: AttributeValue) -> Value {
    let raw = encode_id(context, value);
    context.engine().database().base(raw)
}

pub(super) fn get(context: &Context, handle: Value) -> Arc<AttributeValue> {
    let engine = context.engine();
    let db = engine.database();
    let index =
        u32::try_from(db.base_value::<i64>(handle)).expect(stringify!(valid attribute handle));
    db.base_value::<Payload>(Value::new(index)).value
}

pub(super) fn boolean(context: &tir_egglog::PrimCtx<'_>, handle: i64) -> Option<bool> {
    let index = u32::try_from(handle).ok()?;
    let payload = context.base_value::<Payload>(Value::new(index));
    match payload.value.as_ref() {
        AttributeValue::Bool(value) => Some(*value),
        _ => None,
    }
}

pub(super) fn case_name(context: &tir_egglog::PrimCtx<'_>, handle: i64) -> Option<String> {
    let index = u32::try_from(handle).ok()?;
    let payload = context.base_value::<Payload>(Value::new(index));
    match payload.value.as_ref() {
        AttributeValue::Str(s) => Some(s.to_string()),
        AttributeValue::Predicate(p) => Some(p.name().to_owned()),
        _ => None,
    }
}

#[allow(dead_code)]
pub(super) fn integer(
    context: &tir_egglog::PrimCtx<'_>,
    handle: i64,
    width: i64,
) -> Option<tir_egglog::sort::BigInt> {
    let index = u32::try_from(handle).ok()?;
    let width = u64::try_from(width).ok()?;
    let payload = context.base_value::<Payload>(Value::new(index));
    let bits = match payload.value.as_ref() {
        AttributeValue::Bool(value) => tir_adt::APInt::new(width, u64::from(*value)),
        AttributeValue::UInt(value) => tir_adt::APInt::new(width, *value),
        value => value.int_at(width)?,
    };
    bits.with_signed(false).to_string().parse().ok()
}

pub(super) fn decode_integer_literal(
    width: u64,
    bits: &tir_egglog::sort::BigInt,
) -> Option<AttributeValue> {
    let printed = bits.to_string();
    let magnitude = printed
        .trim_start_matches('-')
        .parse::<tir_adt::APInt>()
        .ok()?;
    let mut value = tir_adt::APInt::from_limbs(width, &magnitude.limbs()).with_signed(true);
    if bits.is_negative() {
        value = value.neg();
    }
    Some(AttributeValue::from_int(&value))
}

pub(super) fn literal(
    context: &tir_egglog::PrimCtx<'_>,
    width: i64,
    bits: tir_egglog::sort::BigInt,
) -> Option<i64> {
    let width = u64::try_from(width).ok()?;
    let value = decode_integer_literal(width, &bits)?;
    Some(i64::from(
        context
            .base(Payload {
                key: Key::Integer { width, bits },
                value: Arc::new(value),
            })
            .raw(),
    ))
}

pub(super) fn int_literal(
    context: &tir_egglog::PrimCtx<'_>,
    width: i64,
    value: i64,
) -> Option<i64> {
    let bits: tir_egglog::sort::BigInt = value.to_string().parse().ok()?;
    literal(context, width, bits)
}

pub(super) fn predicate(context: &tir_egglog::PrimCtx<'_>, name: String) -> Option<i64> {
    let pred = crate::attributes::Predicate::parse(&name)?;
    Some(i64::from(
        context
            .base(Payload {
                key: Key::Predicate(pred),
                value: Arc::new(AttributeValue::Predicate(pred)),
            })
            .raw(),
    ))
}

pub(super) fn type_value(context: &tir_egglog::PrimCtx<'_>, handle: i64) -> Option<i64> {
    let index = u32::try_from(handle).ok()?;
    let payload = context.base_value::<Payload>(Value::new(index));
    match payload.value.as_ref() {
        AttributeValue::Type(ty) => Some(i64::from(ty.number())),
        _ => None,
    }
}

pub(super) fn case_at(context: &tir_egglog::PrimCtx<'_>, handle: i64, idx: i64) -> Option<String> {
    let index = u32::try_from(handle).ok()?;
    let slot = usize::try_from(idx).ok()?;
    let payload = context.base_value::<Payload>(Value::new(index));
    match payload.value.as_ref() {
        AttributeValue::Array(items) => match items.get(slot)? {
            AttributeValue::UInt(v) => Some(v.to_string()),
            AttributeValue::Int(v) => Some(v.to_string()),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn int_to_string(_: &tir_egglog::PrimCtx<'_>, value: i64) -> Option<String> {
    Some(value.to_string())
}

pub(super) fn bit_value(context: &tir_egglog::PrimCtx<'_>, handle: i64) -> Option<i64> {
    let index = u32::try_from(handle).ok()?;
    let payload = context.base_value::<Payload>(Value::new(index));
    match payload.value.as_ref() {
        AttributeValue::Bool(b) => Some(i64::from(*b)),
        AttributeValue::Int(0) | AttributeValue::UInt(0) => Some(0),
        AttributeValue::Int(1 | -1) | AttributeValue::UInt(1) => Some(1),
        AttributeValue::Wide(limbs) => Some((limbs.first().copied().unwrap_or(0) & 1) as i64),
        _ => None,
    }
}

pub(super) fn int_attr_value(context: &tir_egglog::PrimCtx<'_>, handle: i64) -> Option<i64> {
    let index = u32::try_from(handle).ok()?;
    let payload = context.base_value::<Payload>(Value::new(index));
    match payload.value.as_ref() {
        AttributeValue::Int(n) => Some(*n),
        AttributeValue::UInt(n) => i64::try_from(*n).ok(),
        _ => None,
    }
}

pub(super) fn fp_exceptions_observable(
    context: &tir_egglog::PrimCtx<'_>,
    handle: i64,
) -> Option<bool> {
    let index = u32::try_from(handle).ok()?;
    let payload = context.base_value::<Payload>(Value::new(index));
    let AttributeValue::Dict(entries) = payload.value.as_ref() else {
        return Some(false);
    };
    let observable = entries
        .get("exceptions")
        .is_some_and(|value| !matches!(value, AttributeValue::Str(mode) if &**mode == "ignore"));
    Some(observable)
}

pub(super) fn int_aligned(_: &tir_egglog::PrimCtx<'_>, offset: i64, align: i64) -> Option<bool> {
    Some(align > 0 && offset >= 0 && offset % align == 0)
}

pub(super) fn inc_last_segment(context: &tir_egglog::PrimCtx<'_>, handle: i64) -> Option<i64> {
    let index = u32::try_from(handle).ok()?;
    let payload = context.base_value::<Payload>(Value::new(index));
    let AttributeValue::Array(items) = payload.value.as_ref() else {
        return None;
    };
    let mut sizes: Vec<u64> = items
        .iter()
        .map(|item| match item {
            AttributeValue::UInt(v) => Some(*v),
            _ => None,
        })
        .collect::<Option<_>>()?;
    *sizes.last_mut()? += 1;
    let updated = AttributeValue::Array(
        sizes
            .iter()
            .copied()
            .map(AttributeValue::UInt)
            .collect::<Vec<_>>()
            .into(),
    );
    Some(i64::from(
        context
            .base(Payload {
                key: Key::Segments(sizes),
                value: Arc::new(updated),
            })
            .raw(),
    ))
}

fn segments(context: &tir_egglog::PrimCtx<'_>, raw: &[i64]) -> Option<i64> {
    let sizes: Vec<u64> = raw
        .iter()
        .map(|&n| u64::try_from(n).ok())
        .collect::<Option<_>>()?;
    let value = AttributeValue::Array(
        sizes
            .iter()
            .copied()
            .map(AttributeValue::UInt)
            .collect::<Vec<_>>()
            .into(),
    );
    Some(i64::from(
        context
            .base(Payload {
                key: Key::Segments(sizes),
                value: Arc::new(value),
            })
            .raw(),
    ))
}

pub(super) fn segments_1(context: &tir_egglog::PrimCtx<'_>, a: i64) -> Option<i64> {
    segments(context, &[a])
}

pub(super) fn segments_2(context: &tir_egglog::PrimCtx<'_>, a: i64, b: i64) -> Option<i64> {
    segments(context, &[a, b])
}

pub(super) fn segments_4(
    context: &tir_egglog::PrimCtx<'_>,
    a: i64,
    b: i64,
    c: i64,
    d: i64,
) -> Option<i64> {
    segments(context, &[a, b, c, d])
}
