// Copyright (c) 2025 egraphs-good
// SPDX-License-Identifier: MIT
// Adapted from egglog 4b5686be, src/sort/bigint.rs. See libs/egglog/LICENSE-MIT.

use std::cmp::Ordering;
use std::fmt;
use std::ops::Add;

use tir_adt::APInt;

use super::{prim, sorts};
use crate::{BaseValue, Database, Signature};

/// An integer of any size: a signed [`APInt`] of the fewest bits that hold
/// it, so equal integers are equal values.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BigInt(APInt);

impl BaseValue for BigInt {}

impl BigInt {
    pub fn new(value: i64) -> Self {
        Self::minimal(APInt::from_i64(value))
    }

    fn minimal(x: APInt) -> Self {
        let x = x.with_signed(true);
        let mag = if x.is_negative() { x.not() } else { x.clone() };
        let w = (x.width() - mag.count_leading_zeros() + 1).min(x.width());
        Self(x.truncate(w).with_signed(true))
    }

    fn at(&self, width: u64) -> APInt {
        self.0.sign_extend(width).with_signed(true)
    }

    fn apply(&self, other: &Self, extra: u64, f: impl Fn(&APInt, &APInt) -> APInt) -> Self {
        let w = self.0.width().max(other.0.width()) + extra;
        Self::minimal(f(&self.at(w), &other.at(w)))
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }
    pub fn is_negative(&self) -> bool {
        self.0.is_negative()
    }
    pub fn to_i64(&self) -> Option<i64> {
        (self.0.width() <= 64).then(|| self.0.to_i64())
    }
    pub fn to_u64(&self) -> Option<u64> {
        (!self.is_negative() && self.0.width() <= 65).then(|| self.0.to_u64())
    }
    fn neg(&self) -> Self {
        Self::minimal(self.at(self.0.width() + 1).neg())
    }
}

impl From<u64> for BigInt {
    fn from(value: u64) -> Self {
        Self::minimal(APInt::from_u64(value).zero_extend(65))
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, other: &BigInt) -> BigInt {
        self.apply(other, 1, APInt::add)
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        let w = self.0.width().max(other.0.width());
        self.at(w).scmp(&other.at(w))
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl std::str::FromStr for BigInt {
    type Err = String;
    fn from_str(text: &str) -> Result<Self, String> {
        let (neg, digits) = match text.strip_prefix('-') {
            Some(d) => (true, d),
            None => (false, text.strip_prefix('+').unwrap_or(text)),
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("`{text}` is no decimal integer"));
        }
        let mag: APInt = digits.parse()?;
        let x = Self::minimal(mag.zero_extend(mag.width() + 1));
        Ok(if neg { x.neg() } else { x })
    }
}

#[rustfmt::skip]
pub(super) fn register_bigint(db: &mut Database) {
    let [z, i, b, s, u] = sorts(db, ["BigInt", "i64", "bool", "String", "Unit"]);
    let shift = |a: BigInt, by: i64, left: bool| -> Option<BigInt> {
        let by = u64::try_from(by).ok()?;
        let w = a.0.width() + if left { by } else { 0 };
        let x = a.at(w);
        Some(BigInt::minimal(if left { x.shl(by) } else { x.ashr(by.min(w - 1)) }))
    };
    prim!(db, "bigint", [i] -> z, |a: i64| Some(BigInt::new(a)));
    prim!(db, "+", [z, z] -> z, |a: BigInt, c: BigInt| Some(&a + &c));
    prim!(db, "-", [z, z] -> z, |a: BigInt, c: BigInt| Some(a.apply(&c, 1, APInt::sub)));
    prim!(db, "*", [z, z] -> z, |a: BigInt, c: BigInt| Some(a.apply(&c, a.0.width().min(c.0.width()), APInt::mul)));
    prim!(db, "/", [z, z] -> z, |a: BigInt, c: BigInt| (!c.is_zero()).then(|| a.apply(&c, 1, APInt::sdiv)));
    prim!(db, "%", [z, z] -> z, |a: BigInt, c: BigInt| (!c.is_zero()).then(|| a.apply(&c, 1, APInt::srem)));
    for n in ["&", "bit_and"] { prim!(db, n, [z, z] -> z, |a: BigInt, c: BigInt| Some(a.apply(&c, 0, APInt::and))); }
    for n in ["|", "bit_or"] { prim!(db, n, [z, z] -> z, |a: BigInt, c: BigInt| Some(a.apply(&c, 0, APInt::or))); }
    prim!(db, "^", [z, z] -> z, |a: BigInt, c: BigInt| Some(a.apply(&c, 0, APInt::xor)));
    for n in ["<<", "shl"] { prim!(db, n, [z, i] -> z, |a: BigInt, n: i64| shift(a, n, true)); }
    prim!(db, ">>", [z, i] -> z, |a: BigInt, n: i64| shift(a, n, false));
    for n in ["not-Z", "bit_not"] { prim!(db, n, [z] -> z, |a: BigInt| Some(BigInt::minimal(a.0.not()))); }
    prim!(db, "bits", [z] -> z, |a: BigInt| {
        let mag = if a.is_negative() { a.neg().0 } else { a.0 };
        i64::try_from(mag.width() - mag.count_leading_zeros()).ok().map(BigInt::new)
    });
    prim!(db, "<", [z, z] -> u, |a: BigInt, c: BigInt| (a < c).then_some(()));
    prim!(db, ">", [z, z] -> u, |a: BigInt, c: BigInt| (a > c).then_some(()));
    prim!(db, "<=", [z, z] -> u, |a: BigInt, c: BigInt| (a <= c).then_some(()));
    prim!(db, ">=", [z, z] -> u, |a: BigInt, c: BigInt| (a >= c).then_some(()));
    prim!(db, "equal", [z, z] -> b, |a: BigInt, c: BigInt| Some(a == c));
    prim!(db, "bool-<", [z, z] -> b, |a: BigInt, c: BigInt| Some(a < c));
    prim!(db, "bool->", [z, z] -> b, |a: BigInt, c: BigInt| Some(a > c));
    prim!(db, "le", [z, z] -> b, |a: BigInt, c: BigInt| Some(a <= c));
    prim!(db, "ge", [z, z] -> b, |a: BigInt, c: BigInt| Some(a >= c));
    prim!(db, "min", [z, z] -> z, |a: BigInt, c: BigInt| Some(a.min(c)));
    prim!(db, "max", [z, z] -> z, |a: BigInt, c: BigInt| Some(a.max(c)));
    for n in ["to-string", "to_string"] { prim!(db, n, [z] -> s, |a: BigInt| Some(a.to_string())); }
    for n in ["from-string", "from_string"] { prim!(db, n, [s] -> z, |a: String| a.parse::<BigInt>().ok()); }
    prim!(db, "fits-unsigned-hex", [s, z] -> b, |digits: String, w: BigInt| {
        let n = u64::from_str_radix(&digits, 16).ok()?;
        Some(BigInt::new(i64::from(u64::BITS - n.leading_zeros())) <= w)
    });
}
