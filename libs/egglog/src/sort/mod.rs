// Copyright (c) 2025 egraphs-good
// SPDX-License-Identifier: MIT
// Adapted from egglog 4b5686be, src/sort/mod.rs and src/sort/{i64,bool,string,unit}.rs. See libs/egglog/LICENSE-MIT.

//! Built-in sorts (`BigInt`, containers) and primitive registration.

mod bigint;
mod containers;

pub use bigint::BigInt;
pub(crate) use containers::register_container_spec;
pub use containers::{
    Container, ContainerKind, MapContainer, MapKind, PairContainer, PairKind, SetContainer,
    SetKind, VecContainer, VecKind,
};

use crate::core::{BaseKind, ContainerSpec, SortDesc};
use crate::vm::Const;
use crate::{
    BaseValue, BaseValues, Database, Literal, NativeIdentity, Signature, SortId, TermDag, TermId,
    Value,
};

pub(crate) const VARIADIC: usize = 8;

pub(crate) trait FromCell: Sized {
    fn from_cell(value: Value, base: &BaseValues) -> Self;
}
pub(crate) trait IntoCell {
    fn into_cell(self, base: &BaseValues) -> Value;
}

impl FromCell for Value {
    fn from_cell(value: Value, _: &BaseValues) -> Self {
        value
    }
}
impl IntoCell for Value {
    fn into_cell(self, _: &BaseValues) -> Value {
        self
    }
}
impl<T: BaseValue> FromCell for T {
    fn from_cell(value: Value, base: &BaseValues) -> Self {
        base.unwrap(value)
    }
}
impl<T: BaseValue> IntoCell for T {
    fn into_cell(self, base: &BaseValues) -> Value {
        base.get(self)
    }
}

macro_rules! prim {
    ($db:expr, $name:expr, [$($input:expr),*] -> $output:expr,
     |$ctx:ident; $($arg:ident: $ty:ty),*| $body:expr) => {
        $db.add_primitive(
            $name,
            Signature { inputs: vec![$($input),*], output: $output },
            move |$ctx, args| {
                let &[$($arg),*] = args else { unreachable!("signature fixes arity") };
                $(let $arg = <$ty as crate::sort::FromCell>::from_cell($arg, $ctx.base_values());)*
                Some(crate::sort::IntoCell::into_cell($body?, $ctx.base_values()))
            },
        )
    };
    ($db:expr, $name:expr, [$($input:expr),*] -> $output:expr, |$($arg:ident: $ty:ty),*| $body:expr) => {
        prim!($db, $name, [$($input),*] -> $output, |ctx; $($arg: $ty),*| $body)
    };
}
pub(crate) use prim;

pub(crate) fn sorts<const N: usize>(db: &Database, names: [&str; N]) -> [SortId; N] {
    names.map(|name| db.sort(name).expect("a declared sort"))
}

#[rustfmt::skip]
pub(crate) fn register_builtins(db: &mut Database) {
    let [i, b, s, u, k] = sorts(db, ["i64", "bool", "String", "Unit", "NativeIdentity"]);
    prim!(db, "+", [i, i] -> i, |a: i64, b: i64| a.checked_add(b));
    prim!(db, "-", [i, i] -> i, |a: i64, b: i64| a.checked_sub(b));
    prim!(db, "*", [i, i] -> i, |a: i64, b: i64| a.checked_mul(b));
    prim!(db, "/", [i, i] -> i, |a: i64, b: i64| a.checked_div(b));
    prim!(db, "%", [i, i] -> i, |a: i64, b: i64| a.checked_rem(b));
    prim!(db, "&", [i, i] -> i, |a: i64, b: i64| Some(a & b));
    prim!(db, "|", [i, i] -> i, |a: i64, b: i64| Some(a | b));
    prim!(db, "^", [i, i] -> i, |a: i64, b: i64| Some(a ^ b));
    prim!(db, "<<", [i, i] -> i, |a: i64, b: i64| u32::try_from(b).ok().and_then(|b| a.checked_shl(b)));
    prim!(db, ">>", [i, i] -> i, |a: i64, b: i64| u32::try_from(b).ok().and_then(|b| a.checked_shr(b)));
    prim!(db, "not-i64", [i] -> i, |a: i64| Some(!a));
    prim!(db, "log2", [i] -> i, |a: i64| a.checked_ilog2().map(i64::from));
    prim!(db, "abs", [i] -> i, |a: i64| a.checked_abs());
    prim!(db, "<", [i, i] -> u, |a: i64, b: i64| (a < b).then_some(()));
    prim!(db, ">", [i, i] -> u, |a: i64, b: i64| (a > b).then_some(()));
    prim!(db, "<=", [i, i] -> u, |a: i64, b: i64| (a <= b).then_some(()));
    prim!(db, ">=", [i, i] -> u, |a: i64, b: i64| (a >= b).then_some(()));
    prim!(db, "equal", [i, i] -> b, |x: i64, y: i64| Some(x == y));
    prim!(db, "less", [i, i] -> b, |x: i64, y: i64| Some(x < y));
    prim!(db, "bool->", [i, i] -> b, |x: i64, y: i64| Some(x > y));
    prim!(db, "bool-<=", [i, i] -> b, |x: i64, y: i64| Some(x <= y));
    prim!(db, "bool->=", [i, i] -> b, |x: i64, y: i64| Some(x >= y));
    prim!(db, "min", [i, i] -> i, |a: i64, b: i64| Some(a.min(b)));
    prim!(db, "max", [i, i] -> i, |a: i64, b: i64| Some(a.max(b)));
    prim!(db, "to-string", [i] -> s, |a: i64| Some(a.to_string()));
    prim!(db, "parse-hex-i64", [s] -> i, |text: String| i64::from_str_radix(&text, 16).ok());
    prim!(db, "hex-power-of-two", [s] -> b, |text: String| u64::from_str_radix(&text, 16).ok().map(u64::is_power_of_two));
    prim!(db, "not", [b] -> b, |a: bool| Some(!a));
    prim!(db, "and", [b, b] -> b, |x: bool, y: bool| Some(x && y));
    prim!(db, "xor", [b, b] -> b, |x: bool, y: bool| Some(x ^ y));
    prim!(db, "=>", [b, b] -> b, |x: bool, y: bool| Some(!x || y));
    prim!(db, "guard", [b] -> u, |a: bool| a.then_some(()));
    prim!(db, "replace", [s, s, s] -> s, |a: String, b: String, c: String| Some(a.replace(&b, &c)));
    prim!(db, "native-ports", [k, i, i] -> u, |id: NativeIdentity, ins: i64, outs: i64| {
        (id.ports() == Some((usize::try_from(ins).ok()?, usize::try_from(outs).ok()?))).then_some(())
    });
    for arity in 0..=VARIADIC {
        db.add_primitive("or", Signature { inputs: vec![b; arity], output: b }, |ctx, args| {
            Some(ctx.base(args.iter().any(|&x| ctx.base_value::<bool>(x))))
        });
        db.add_primitive("+", Signature { inputs: vec![s; arity], output: s }, |ctx, args| {
            Some(ctx.base(args.iter().map(|&x| ctx.base_value::<String>(x)).collect::<String>()))
        });
    }
    bigint::register_bigint(db);
    for idx in 0..db.sorts.len() {
        register_generic(db, SortId::new(idx));
    }
}

#[rustfmt::skip]
pub(crate) fn register_generic(db: &mut Database, x: SortId) {
    let [b, u] = sorts(db, ["bool", "Unit"]);
    prim!(db, "!=", [x, x] -> u, |l: Value, r: Value| (l != r).then_some(()));
    prim!(db, "bool-!=", [x, x] -> b, |l: Value, r: Value| Some(l != r));
    prim!(db, "value-eq", [x, x] -> u, |l: Value, r: Value| (l == r).then_some(()));
    prim!(db, "ordering-min", [x, x] -> x, |l: Value, r: Value| Some(l.min(r)));
    prim!(db, "ordering-max", [x, x] -> x, |l: Value, r: Value| Some(l.max(r)));
}

pub(crate) fn inner_values(db: &Database, sort: SortId, value: Value) -> Vec<(SortId, Value)> {
    let SortDesc::Container { spec, elems, .. } = db.sorts[sort.index()].desc else {
        return Vec::new();
    };
    let data = match spec {
        ContainerSpec::Vec => db
            .container_value::<VecContainer>(value)
            .map(|c| c.data.as_slice()),
        ContainerSpec::Set => db
            .container_value::<SetContainer>(value)
            .map(|c| c.data.as_slice()),
        ContainerSpec::Map => db
            .container_value::<MapContainer>(value)
            .map(|c| c.data.as_slice()),
        ContainerSpec::Pair => db
            .container_value::<PairContainer>(value)
            .map(|c| c.data.as_slice()),
    };
    let arity = spec.arity();
    data.unwrap_or(&[])
        .iter()
        .enumerate()
        .map(|(i, &v)| (elems[i % arity], v))
        .collect()
}

pub(crate) fn reconstruct_base(
    db: &Database,
    sort: SortId,
    value: Value,
    termdag: &mut TermDag,
) -> TermId {
    let (base, schema) = (db.base_values(), &db.sorts[sort.index()]);
    match schema.desc {
        SortDesc::Base(BaseKind::I64) => termdag.lit(Literal::Int(base.unwrap(value))),
        SortDesc::Base(BaseKind::F64) => termdag.lit(Literal::Float(base.unwrap(value))),
        SortDesc::Base(BaseKind::Bool) => termdag.lit(Literal::Bool(base.unwrap(value))),
        SortDesc::Base(BaseKind::String) => termdag.lit(Literal::String(base.unwrap(value))),
        SortDesc::Base(BaseKind::Unit) => termdag.lit(Literal::Unit),
        SortDesc::Base(BaseKind::NativeIdentity) => {
            termdag.lit(Literal::Native(base.unwrap(value)))
        }
        SortDesc::Base(BaseKind::BigInt) => {
            let digits = termdag.lit(Literal::String(base.unwrap::<BigInt>(value).to_string()));
            termdag.app("from-string".into(), vec![digits])
        }
        _ => termdag.var(format!("{}#{}", schema.name, value.raw())),
    }
}

pub(crate) fn reconstruct_container(
    db: &Database,
    sort: SortId,
    termdag: &mut TermDag,
    mut terms: Vec<TermId>,
) -> TermId {
    let SortDesc::Container { spec, .. } = db.sorts[sort.index()].desc else {
        return termdag.app(db.sorts[sort.index()].name.clone(), terms);
    };
    let (head, arity) = match spec {
        ContainerSpec::Vec => (
            if terms.is_empty() {
                "vec-empty"
            } else {
                "vec-of"
            },
            1,
        ),
        ContainerSpec::Set => ("set-of", 1),
        ContainerSpec::Map => ("map-of", 2),
        ContainerSpec::Pair => ("pair", 2),
    };
    if matches!(spec, ContainerSpec::Set | ContainerSpec::Map) {
        let mut groups: Vec<&[TermId]> = terms.chunks(arity).collect();
        groups.sort_by(|a, b| termdag.ast_cmp(a[0], b[0]));
        if spec == ContainerSpec::Set {
            groups.dedup_by(|a, b| a[0] == b[0]);
        }
        terms = groups.concat();
    }
    termdag.app(head.into(), terms)
}

pub(crate) fn make_container(db: &mut Database, sort: SortId, data: Vec<Value>) -> Option<Value> {
    let SortDesc::Container { spec, ids, .. } = db.sorts[sort.index()].desc else {
        return None;
    };
    Some(match spec {
        ContainerSpec::Vec => db.container(VecContainer::new(data, ids)),
        ContainerSpec::Set => db.container(SetContainer::new(data, ids)),
        ContainerSpec::Map => db.container(MapContainer::new(data, ids)),
        ContainerSpec::Pair => db.container(PairContainer::new(data, ids)),
    })
}

pub(crate) fn intern(db: &mut Database, sort: SortId, value: &Const) -> Option<Value> {
    match (value, db.sorts[sort.index()].desc) {
        (Const::Lit(Literal::Int(x)), SortDesc::Base(BaseKind::I64)) => Some(db.base(*x)),
        (Const::Lit(Literal::Float(x)), SortDesc::Base(BaseKind::F64)) => Some(db.base(*x)),
        (Const::Lit(Literal::String(x)), SortDesc::Base(BaseKind::String)) => {
            Some(db.base(x.clone()))
        }
        (Const::Lit(Literal::Bool(x)), SortDesc::Base(BaseKind::Bool)) => Some(db.base(*x)),
        (Const::Lit(Literal::Unit), SortDesc::Base(BaseKind::Unit)) => Some(db.base(())),
        (Const::Lit(Literal::Native(x)), SortDesc::Base(BaseKind::NativeIdentity)) => {
            Some(db.base(*x))
        }
        (Const::BigInt(s), SortDesc::Base(BaseKind::BigInt)) => {
            Some(db.base(s.parse::<BigInt>().ok()?))
        }
        (Const::Elems(elements), SortDesc::Container { spec, elems, .. }) => {
            let arity = spec.arity();
            let data: Vec<Value> = elements
                .iter()
                .enumerate()
                .map(|(i, c)| intern(db, elems[i % arity], c))
                .collect::<Option<_>>()?;
            make_container(db, sort, data)
        }
        _ => None,
    }
}
