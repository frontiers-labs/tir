// Copyright (c) 2025 egraphs-good
// SPDX-License-Identifier: MIT
// Adapted from egglog 4b5686be, core-relations/src/base_values/mod.rs. See libs/egglog/LICENSE-MIT.

use std::any::{Any, TypeId};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Mutex};

use tir_adt::FxBuildHasher;

use super::Value;

const NATIVE_TAG: u32 = 0xf000_0000;
const TOP_BIT: u32 = 1 << 31;

/// A plain Rust type whose values a [`Database`](crate::Database) stores in its cells.
pub trait BaseValue: Clone + Hash + Eq + Debug + Send + Sync + 'static {
    const MAY_UNBOX: bool = false;
    fn try_box(&self) -> Option<Value> {
        None
    }
    fn try_unbox(_value: Value) -> Option<Self> {
        None
    }
}

impl BaseValue for String {}

macro_rules! impl_small_base {
    ($($ty:ty),+) => {$(
        impl BaseValue for $ty {
            const MAY_UNBOX: bool = true;
            fn try_box(&self) -> Option<Value> { Some(Value::new(*self as u32)) }
            fn try_unbox(value: Value) -> Option<Self> { Some(value.raw() as $ty) }
        }
    )+};
}

macro_rules! impl_medium_base {
    ($($ty:ty),+) => {$(
        impl BaseValue for $ty {
            const MAY_UNBOX: bool = true;
            fn try_box(&self) -> Option<Value> {
                (*self & (TOP_BIT - 1) as $ty == *self).then(|| Value::new(*self as u32))
            }
            fn try_unbox(value: Value) -> Option<Self> {
                (value.raw() & TOP_BIT == 0).then_some(value.raw() as $ty)
            }
        }
    )+};
}

impl_small_base!(u8, u16, i8, i16, u32, i32);
impl_medium_base!(u64, i64, usize, isize);

impl BaseValue for bool {
    const MAY_UNBOX: bool = true;
    fn try_box(&self) -> Option<Value> {
        Some(Value::new(u32::from(*self)))
    }
    fn try_unbox(value: Value) -> Option<Self> {
        Some(value.raw() != 0)
    }
}

impl BaseValue for () {
    const MAY_UNBOX: bool = true;
    fn try_box(&self) -> Option<Value> {
        Some(Value::new(0))
    }
    fn try_unbox(_: Value) -> Option<Self> {
        Some(())
    }
}

/// An `f64` with a total order, so it can be a [`BaseValue`].
#[derive(Clone, Copy, Debug)]
pub struct F64(pub f64);

impl PartialEq for F64 {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}
impl Eq for F64 {}
impl Hash for F64 {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.to_bits().hash(state);
    }
}
impl PartialOrd for F64 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for F64 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}
impl BaseValue for F64 {}

struct InternTable<P> {
    ids: HashMap<P, u32, FxBuildHasher>,
    values: Vec<P>,
}

type BaseMap = HashMap<TypeId, Box<dyn Any + Send + Sync>, FxBuildHasher>;

/// Intern tables for base values of a [`Database`](crate::Database), created on demand per type.
#[derive(Clone, Default)]
pub struct BaseValues {
    types: Arc<Mutex<BaseMap>>,
}

impl BaseValues {
    pub fn get<P: BaseValue>(&self, p: P) -> Value {
        if P::MAY_UNBOX
            && let Some(value) = p.try_box()
        {
            return value;
        }
        let mut types = self.types.lock().expect("intern lock");
        let table = types
            .entry(TypeId::of::<P>())
            .or_insert_with(|| {
                Box::new(InternTable::<P> {
                    ids: HashMap::default(),
                    values: Vec::new(),
                })
            })
            .downcast_mut::<InternTable<P>>()
            .expect("one table per type");
        let next = u32::try_from(table.values.len()).expect("interned values fit in u32");
        let id = *table.ids.entry(p).or_insert_with_key(|p| {
            table.values.push(p.clone());
            next
        });
        if TypeId::of::<P>() == TypeId::of::<super::NativeIdentity>() {
            assert!(id < !NATIVE_TAG, "native identity capacity");
            return Value::new(NATIVE_TAG | id);
        }
        let offset = if P::MAY_UNBOX { TOP_BIT } else { 0 };
        Value::new(
            id.checked_add(offset)
                .filter(|&id| id < NATIVE_TAG)
                .expect("scalar values cannot overlap native identities"),
        )
    }

    fn read_interned<P: BaseValue>(&self, index: usize) -> Option<P> {
        self.types
            .lock()
            .expect("intern lock")
            .get(&TypeId::of::<P>())?
            .downcast_ref::<InternTable<P>>()?
            .values
            .get(index)
            .cloned()
    }

    pub(crate) fn native<P: BaseValue>(&self, value: Value) -> Option<P> {
        self.read_interned(value.raw().checked_sub(NATIVE_TAG)? as usize)
    }

    pub fn try_read<P: BaseValue>(&self, value: Value) -> Option<P> {
        if TypeId::of::<P>() == TypeId::of::<super::NativeIdentity>() {
            return self.native(value);
        }
        if P::MAY_UNBOX
            && let Some(v) = P::try_unbox(value)
        {
            return Some(v);
        }
        let offset = if P::MAY_UNBOX { TOP_BIT } else { 0 };
        self.read_interned(value.raw().checked_sub(offset)? as usize)
    }

    pub fn unwrap<P: BaseValue>(&self, value: Value) -> P {
        self.try_read(value)
            .expect("an interned cell of the requested sort")
    }
}
