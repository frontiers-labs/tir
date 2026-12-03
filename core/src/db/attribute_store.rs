use std::{
    hash::{Hash, Hasher},
    sync::{
        Arc,
        atomic::{AtomicU32, Ordering},
    },
};

use tir_egglog::{BaseValue, Database, PrimCtx, Value};

use crate::attributes::AttributeValue;

#[derive(Clone, Debug)]
struct Payload {
    key: Key,
    value: Arc<AttributeValue>,
    opaque_pointer_width: Option<OpaquePointerWidth>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum OpaquePointerWidth {
    Known(u32),
    Invalid,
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
    SignedInt(i64),
    BlockRef(u32),
    Child(u32, u32),
    Array1(u32),
    ArrayAppend(u32, u32),
    Dict1(String, u32),
    DictInsert(u32, String, u32),
    PhysicalRegister(crate::attributes::RegisterAttr),
    Assignment(Vec<(u32, crate::backend::regalloc::RegClassId, u16)>),
    SpillSlots(Vec<(u32, i64)>),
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

fn payload(context: &PrimCtx<'_>, handle: i64) -> Option<Arc<AttributeValue>> {
    let index = u32::try_from(handle).ok()?;
    Some(context.base_value::<Payload>(Value::new(index)).value)
}

fn intern_payload(context: &PrimCtx<'_>, key: Key, value: AttributeValue) -> i64 {
    i64::from(
        context
            .base(Payload {
                key,
                value: Arc::new(value),
                opaque_pointer_width: None,
            })
            .raw(),
    )
}

pub(crate) fn opaque_pointer_width(
    terms: &crate::ty::Terms,
    value: &AttributeValue,
) -> Option<OpaquePointerWidth> {
    match value {
        AttributeValue::LayoutSpec(spec) => {
            let opaque = crate::ptr::opaque_pointer(terms);
            spec.entry_for(terms, opaque).map(|_| {
                spec.entry_layout(terms, opaque)
                    .and_then(|(size, _, _)| u32::try_from(size).ok())
                    .map_or(OpaquePointerWidth::Invalid, OpaquePointerWidth::Known)
            })
        }
        _ => None,
    }
}

pub(crate) fn encode_id(
    db: &Database,
    next_id: &AtomicU32,
    value: AttributeValue,
    opaque_pointer_width: Option<OpaquePointerWidth>,
) -> i64 {
    let id = next_id.fetch_add(1, Ordering::Relaxed);
    let payload = db.base(Payload {
        key: Key::Native(id),
        value: Arc::new(value),
        opaque_pointer_width,
    });
    i64::from(payload.raw())
}

pub(crate) fn get(db: &Database, handle: Value) -> Arc<AttributeValue> {
    let index = u32::try_from(db.base_value::<i64>(handle)).expect("valid attribute handle");
    db.base_value::<Payload>(Value::new(index)).value
}

pub(super) fn boolean(context: &PrimCtx<'_>, handle: i64) -> Option<bool> {
    match payload(context, handle)?.as_ref() {
        AttributeValue::Bool(value) => Some(*value),
        _ => None,
    }
}

pub(super) fn case_name(context: &PrimCtx<'_>, handle: i64) -> Option<String> {
    match payload(context, handle)?.as_ref() {
        AttributeValue::Str(s) => Some(s.to_string()),
        AttributeValue::Predicate(p) => Some(p.name().to_owned()),
        _ => None,
    }
}

pub(super) fn integer(
    context: &PrimCtx<'_>,
    handle: i64,
    width: i64,
) -> Option<tir_egglog::sort::BigInt> {
    let width = u64::try_from(width).ok()?;
    let value = payload(context, handle)?;
    let bits = match value.as_ref() {
        AttributeValue::Bool(v) => tir_adt::APInt::new(width, u64::from(*v)),
        AttributeValue::UInt(v) => tir_adt::APInt::new(width, *v),
        v => v.int_at(width)?,
    };
    bits.with_signed(false).to_string().parse().ok()
}

fn decode_integer_literal(width: u64, bits: &tir_egglog::sort::BigInt) -> Option<AttributeValue> {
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
    context: &PrimCtx<'_>,
    width: i64,
    bits: tir_egglog::sort::BigInt,
) -> Option<i64> {
    let width = u64::try_from(width).ok()?;
    let value = decode_integer_literal(width, &bits)?;
    Some(intern_payload(context, Key::Integer { width, bits }, value))
}

pub(super) fn int_literal(context: &PrimCtx<'_>, width: i64, value: i64) -> Option<i64> {
    let bits: tir_egglog::sort::BigInt = value.to_string().parse().ok()?;
    literal(context, width, bits)
}

pub(super) fn signed_int(context: &PrimCtx<'_>, value: i64) -> Option<i64> {
    Some(intern_payload(
        context,
        Key::SignedInt(value),
        AttributeValue::Int(value),
    ))
}

pub(super) fn block_ref(context: &PrimCtx<'_>, block: u32) -> Option<i64> {
    Some(intern_payload(
        context,
        Key::BlockRef(block),
        AttributeValue::Block(crate::BlockId::new(block)),
    ))
}

pub(super) fn operand_segments(
    context: &PrimCtx<'_>,
    value_count: i64,
    pinned_mask: i64,
    state_count: i64,
) -> Option<i64> {
    let values = usize::try_from(value_count).ok()?;
    let states = u64::try_from(state_count).ok()?;
    let mask = u64::try_from(pinned_mask).ok()?;
    let mut sizes = Vec::with_capacity(values + 1);
    for i in 0..values {
        sizes.push(if (mask >> i) & 1 != 0 { 0 } else { 1 });
    }
    sizes.push(states);
    Some(intern_segments(context, sizes))
}

pub(super) fn predicate(context: &PrimCtx<'_>, name: String) -> Option<i64> {
    let pred = crate::attributes::Predicate::parse(&name)?;
    Some(intern_payload(
        context,
        Key::Predicate(pred),
        AttributeValue::Predicate(pred),
    ))
}

pub(super) fn type_value(context: &PrimCtx<'_>, handle: i64) -> Option<i64> {
    match payload(context, handle)?.as_ref() {
        AttributeValue::Type(ty) => Some(i64::from(ty.number())),
        _ => None,
    }
}

pub(super) fn case_at(context: &PrimCtx<'_>, handle: i64, idx: i64) -> Option<String> {
    let slot = usize::try_from(idx).ok()?;
    match payload(context, handle)?.as_ref() {
        AttributeValue::Array(items) => match items.get(slot)? {
            AttributeValue::UInt(v) => Some(v.to_string()),
            AttributeValue::Int(v) => Some(v.to_string()),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn int_to_string(_: &PrimCtx<'_>, value: i64) -> Option<String> {
    Some(value.to_string())
}

pub(super) fn bit_value(context: &PrimCtx<'_>, handle: i64) -> Option<i64> {
    match payload(context, handle)?.as_ref() {
        AttributeValue::Bool(b) => Some(i64::from(*b)),
        AttributeValue::Int(0) | AttributeValue::UInt(0) => Some(0),
        AttributeValue::Int(1 | -1) | AttributeValue::UInt(1) => Some(1),
        AttributeValue::Wide(limbs) => Some((limbs.first().copied().unwrap_or(0) & 1) as i64),
        _ => None,
    }
}

pub(super) fn int_attr_value(context: &PrimCtx<'_>, handle: i64) -> Option<i64> {
    match payload(context, handle)?.as_ref() {
        AttributeValue::Int(n) => Some(*n),
        AttributeValue::UInt(n) => i64::try_from(*n).ok(),
        _ => None,
    }
}

pub(super) fn fp_exceptions_observable(context: &PrimCtx<'_>, handle: i64) -> Option<bool> {
    let value = payload(context, handle)?;
    let AttributeValue::Dict(entries) = value.as_ref() else {
        return Some(false);
    };
    Some(
        entries
            .get("exceptions")
            .is_some_and(|v| !matches!(v, AttributeValue::Str(mode) if &**mode == "ignore")),
    )
}

pub(super) fn int_aligned(_: &PrimCtx<'_>, offset: i64, align: i64) -> Option<bool> {
    Some(align > 0 && offset >= 0 && offset % align == 0)
}

fn intern_segments(context: &PrimCtx<'_>, sizes: Vec<u64>) -> i64 {
    let value = AttributeValue::Array(
        sizes
            .iter()
            .copied()
            .map(AttributeValue::UInt)
            .collect::<Vec<_>>()
            .into(),
    );
    intern_payload(context, Key::Segments(sizes), value)
}

pub(super) fn inc_last_segment(context: &PrimCtx<'_>, handle: i64) -> Option<i64> {
    let value = payload(context, handle)?;
    let AttributeValue::Array(items) = value.as_ref() else {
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
    Some(intern_segments(context, sizes))
}

fn segments(context: &PrimCtx<'_>, raw: &[i64]) -> Option<i64> {
    let sizes: Vec<u64> = raw
        .iter()
        .map(|&n| u64::try_from(n).ok())
        .collect::<Option<_>>()?;
    Some(intern_segments(context, sizes))
}

pub(super) fn segments_1(context: &PrimCtx<'_>, a: i64) -> Option<i64> {
    segments(context, &[a])
}

pub(super) fn segments_2(context: &PrimCtx<'_>, a: i64, b: i64) -> Option<i64> {
    segments(context, &[a, b])
}

pub(super) fn segments_3(context: &PrimCtx<'_>, a: i64, b: i64, c: i64) -> Option<i64> {
    segments(context, &[a, b, c])
}

pub(super) fn segments_4(context: &PrimCtx<'_>, a: i64, b: i64, c: i64, d: i64) -> Option<i64> {
    segments(context, &[a, b, c, d])
}

pub(super) fn attr_dict_len(context: &PrimCtx<'_>, handle: i64) -> Option<i64> {
    let value = payload(context, handle)?;
    let AttributeValue::Dict(dict) = value.as_ref() else {
        return None;
    };
    i64::try_from(dict.len()).ok()
}

pub(super) fn attr_dict_key(context: &PrimCtx<'_>, handle: i64, idx: i64) -> Option<String> {
    let idx = usize::try_from(idx).ok()?;
    let value = payload(context, handle)?;
    let AttributeValue::Dict(dict) = value.as_ref() else {
        return None;
    };
    Some(dict.keys().nth(idx)?.clone())
}

pub(super) fn attr_dict_val(context: &PrimCtx<'_>, handle: i64, idx: i64) -> Option<i64> {
    let parent = u32::try_from(handle).ok()?;
    let slot = u32::try_from(idx).ok()?;
    let value = payload(context, handle)?;
    let AttributeValue::Dict(dict) = value.as_ref() else {
        return None;
    };
    let entry = dict.values().nth(slot as usize)?.clone();
    Some(intern_payload(context, Key::Child(parent, slot), entry))
}

pub(super) fn attr_array_len(context: &PrimCtx<'_>, handle: i64) -> Option<i64> {
    let value = payload(context, handle)?;
    let AttributeValue::Array(items) = value.as_ref() else {
        return None;
    };
    i64::try_from(items.len()).ok()
}

pub(super) fn attr_array_get(context: &PrimCtx<'_>, handle: i64, idx: i64) -> Option<i64> {
    let parent = u32::try_from(handle).ok()?;
    let slot = u32::try_from(idx).ok()?;
    let value = payload(context, handle)?;
    let AttributeValue::Array(items) = value.as_ref() else {
        return None;
    };
    let entry = items.get(slot as usize)?.clone();
    Some(intern_payload(context, Key::Child(parent, slot), entry))
}

pub(super) fn attr_array_1(context: &PrimCtx<'_>, item: i64) -> Option<i64> {
    let val = payload(context, item)?.as_ref().clone();
    Some(intern_payload(
        context,
        Key::Array1(u32::try_from(item).ok()?),
        AttributeValue::Array(vec![val].into()),
    ))
}

pub(super) fn attr_array_append(context: &PrimCtx<'_>, array: i64, item: i64) -> Option<i64> {
    let value = payload(context, array)?;
    let AttributeValue::Array(items) = value.as_ref() else {
        return None;
    };
    let mut items = items.to_vec();
    items.push(payload(context, item)?.as_ref().clone());
    Some(intern_payload(
        context,
        Key::ArrayAppend(u32::try_from(array).ok()?, u32::try_from(item).ok()?),
        AttributeValue::Array(items.into()),
    ))
}

pub(super) fn attr_dict_1(context: &PrimCtx<'_>, key: String, val: i64) -> Option<i64> {
    let v = payload(context, val)?.as_ref().clone();
    let mut entries = std::collections::BTreeMap::new();
    entries.insert(key.clone(), v);
    Some(intern_payload(
        context,
        Key::Dict1(key, u32::try_from(val).ok()?),
        AttributeValue::Dict(entries.into()),
    ))
}

pub(super) fn attr_dict_insert(
    context: &PrimCtx<'_>,
    dict: i64,
    key: String,
    val: i64,
) -> Option<i64> {
    let value = payload(context, dict)?;
    let AttributeValue::Dict(entries) = value.as_ref() else {
        return None;
    };
    let mut entries = entries.as_ref().clone();
    entries.insert(key.clone(), payload(context, val)?.as_ref().clone());
    Some(intern_payload(
        context,
        Key::DictInsert(u32::try_from(dict).ok()?, key, u32::try_from(val).ok()?),
        AttributeValue::Dict(entries.into()),
    ))
}

fn phys_reg_entry(
    context: &PrimCtx<'_>,
    handle: i64,
) -> Option<(crate::backend::regalloc::RegClassId, u16)> {
    match payload(context, handle)?.as_ref() {
        AttributeValue::Register(crate::attributes::RegisterAttr::Physical { class, index }) => {
            Some((*class, *index))
        }
        _ => None,
    }
}

pub(super) fn phys_reg_class(context: &PrimCtx<'_>, handle: i64) -> Option<String> {
    Some(phys_reg_entry(context, handle)?.0.name().to_owned())
}

pub(super) fn phys_reg_index(context: &PrimCtx<'_>, handle: i64) -> Option<i64> {
    Some(i64::from(phys_reg_entry(context, handle)?.1))
}

pub(super) fn assignment_attr(context: &PrimCtx<'_>, entries: Vec<(u32, i64)>) -> Option<i64> {
    let mut resolved = Vec::with_capacity(entries.len());
    for (val_raw, reg_handle) in entries {
        let value = payload(context, reg_handle)?;
        let AttributeValue::Register(crate::attributes::RegisterAttr::Physical { class, index }) =
            value.as_ref()
        else {
            return None;
        };
        resolved.push((val_raw, *class, *index));
    }
    resolved.sort_unstable_by_key(|&(v, _, _)| v);
    let attr_items: Vec<AttributeValue> = resolved
        .iter()
        .map(|&(v, class, index)| {
            AttributeValue::Register(crate::attributes::RegisterAttr::Assigned {
                value: crate::ValueId::from_number(v),
                class,
                index,
            })
        })
        .collect();
    Some(intern_payload(
        context,
        Key::Assignment(resolved),
        AttributeValue::Array(attr_items.into()),
    ))
}

pub(super) fn assigned_register(context: &PrimCtx<'_>, handle: i64, value: u32) -> Option<i64> {
    let payload = context.base_value::<Payload>(Value::new(u32::try_from(handle).ok()?));
    let Key::Assignment(entries) = &payload.key else {
        return None;
    };
    let slot = entries.binary_search_by_key(&value, |entry| entry.0).ok()?;
    let (_, class, index) = entries[slot];
    let reg = crate::attributes::RegisterAttr::Physical { class, index };
    Some(intern_payload(
        context,
        Key::PhysicalRegister(reg),
        AttributeValue::Register(reg),
    ))
}

pub(super) fn spill_slot(context: &PrimCtx<'_>, handle: i64, value: u32) -> Option<i64> {
    let payload = context.base_value::<Payload>(Value::new(u32::try_from(handle).ok()?));
    let Key::SpillSlots(entries) = &payload.key else {
        return None;
    };
    let index = entries.binary_search_by_key(&value, |entry| entry.0).ok()?;
    Some(entries[index].1)
}

pub(super) fn spill_slots_attr(context: &PrimCtx<'_>, mut entries: Vec<(u32, i64)>) -> Option<i64> {
    entries.sort_unstable_by_key(|&(v, _)| v);
    let items: Vec<AttributeValue> = entries
        .iter()
        .map(|&(v, slot)| {
            AttributeValue::Array(
                vec![
                    AttributeValue::Value(crate::ValueId::from_number(v)),
                    AttributeValue::Int(slot),
                ]
                .into(),
            )
        })
        .collect();
    Some(intern_payload(
        context,
        Key::SpillSlots(entries),
        AttributeValue::Array(items.into()),
    ))
}

pub(crate) fn layout_spec(
    context: &PrimCtx<'_>,
    handle: i64,
) -> Option<Arc<crate::layout::LayoutSpec>> {
    match payload(context, handle)?.as_ref() {
        AttributeValue::LayoutSpec(spec) => Some(spec.clone()),
        _ => None,
    }
}

pub(super) fn layout_index_option(context: &tir_egglog::PrimCtx<'_>, handle: i64) -> Option<i64> {
    let index = u32::try_from(handle).ok()?;
    let payload = context
        .base_values()
        .try_read::<Payload>(Value::new(index))?;
    let AttributeValue::LayoutSpec(spec) = payload.value.as_ref() else {
        return None;
    };
    Some(
        spec.option("index")?
            .as_int()
            .and_then(|value| u32::try_from(value).ok())
            .map_or(-1, i64::from),
    )
}

pub(super) fn layout_opaque_pointer_width(
    context: &tir_egglog::PrimCtx<'_>,
    handle: i64,
) -> Option<i64> {
    let index = u32::try_from(handle).ok()?;
    let payload = context
        .base_values()
        .try_read::<Payload>(Value::new(index))?;
    match payload.opaque_pointer_width? {
        OpaquePointerWidth::Known(width) => Some(i64::from(width)),
        OpaquePointerWidth::Invalid => Some(-1),
    }
}

pub(crate) fn signature_segments_length(
    context: &tir_egglog::PrimCtx<'_>,
    handle: i64,
) -> Option<i64> {
    let payload = context
        .base_values()
        .try_read::<Payload>(Value::new(u32::try_from(handle).ok()?))?;
    match payload.value.as_ref() {
        AttributeValue::Array(items) => i64::try_from(items.len()).ok(),
        _ => None,
    }
}

pub(crate) fn signature_segment_size(
    context: &tir_egglog::PrimCtx<'_>,
    handle: i64,
    index: i64,
) -> Option<i64> {
    let payload = context
        .base_values()
        .try_read::<Payload>(Value::new(u32::try_from(handle).ok()?))?;
    let AttributeValue::Array(items) = payload.value.as_ref() else {
        return None;
    };
    match items.get(usize::try_from(index).ok()?)? {
        AttributeValue::UInt(size) => i64::try_from(*size).ok(),
        AttributeValue::Int(size) if *size >= 0 => Some(*size),
        _ => None,
    }
}

pub(crate) fn signature_attribute_matches(
    context: &tir_egglog::PrimCtx<'_>,
    handle: i64,
    kind: String,
    vocabulary: String,
) -> Option<bool> {
    let payload = context
        .base_values()
        .try_read::<Payload>(Value::new(u32::try_from(handle).ok()?))?;
    let kind = kind.strip_prefix('?').unwrap_or(&kind);
    let value = payload.value.as_ref();
    Some(
        crate::operation::attr_type_matches(kind, value)
            && match value {
                AttributeValue::Predicate(predicate) if !vocabulary.is_empty() => vocabulary
                    .split_ascii_whitespace()
                    .any(|name| name == predicate.name()),
                _ => true,
            },
    )
}
