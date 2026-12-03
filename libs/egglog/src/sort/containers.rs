// Copyright (c) 2025 egraphs-good
// SPDX-License-Identifier: MIT
// Adapted from egglog 4b5686be, src/sort/{vec,set,map,pair}.rs. See libs/egglog/LICENSE-MIT.

//! Container sorts (`Vec`, `Set`, `Map`, `Pair`) sharing one generic [`Container`].

use std::collections::HashMap;
use std::fmt::Debug;
use std::hash::Hash;
use std::marker::PhantomData;

use tir_adt::FxBuildHasher;

use super::{VARIADIC, prim, sorts};
use crate::core::{BaseKind, ContainerSpec, SortDesc};
use crate::{ContainerValue, Database, Error, PrimCtx, Signature, SortId, SortKind, Value};

pub trait ContainerKind: 'static + Clone + Debug + Default + Hash + Eq + Send + Sync {
    #[doc(hidden)]
    const SPEC_CODE: u32;
    fn normalize(_data: &mut Vec<Value>) {}
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Container<K> {
    pub data: Vec<Value>,
    ids: [bool; 2],
    kind: PhantomData<K>,
}

impl<K: ContainerKind> Container<K> {
    pub fn new(mut data: Vec<Value>, ids: [bool; 2]) -> Self {
        K::normalize(&mut data);
        Self {
            data,
            ids,
            kind: PhantomData,
        }
    }
}

impl<K: ContainerKind> ContainerValue for Container<K> {
    fn rebuild_contents(&mut self, find: &dyn Fn(Value) -> Value) -> bool {
        let mut changed = false;
        for (i, v) in self.data.iter_mut().enumerate() {
            if self.ids[i % 2] {
                let f = find(*v);
                changed |= f != *v;
                *v = f;
            }
        }
        K::normalize(&mut self.data);
        changed
    }

    fn iter(&self) -> impl Iterator<Item = Value> + '_ {
        self.data
            .iter()
            .enumerate()
            .filter(|(i, _)| self.ids[*i % 2])
            .map(|(_, &v)| v)
    }
}

macro_rules! kind {
    ($kind:ident, $code:literal $(, $norm:ident)?) => {
        #[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
        pub struct $kind;
        impl ContainerKind for $kind {
            const SPEC_CODE: u32 = $code;
            $(fn normalize(data: &mut Vec<Value>) { $norm(data) })?
        }
    };
}

kind!(VecKind, 3);
kind!(SetKind, 4, sorted_set);
kind!(MapKind, 6, sorted_map);
kind!(PairKind, 7);

fn sorted_set(data: &mut Vec<Value>) {
    data.sort_unstable();
    data.dedup();
}

fn sorted_map(data: &mut Vec<Value>) {
    let mut pairs: Vec<[Value; 2]> = data.chunks(2).map(|kv| [kv[0], kv[1]]).collect();
    pairs.reverse();
    pairs.sort_by_key(|kv| kv[0]);
    pairs.dedup_by_key(|kv| kv[0]);
    *data = pairs.concat();
}

pub type VecContainer = Container<VecKind>;
pub type SetContainer = Container<SetKind>;
pub type MapContainer = Container<MapKind>;
pub type PairContainer = Container<PairKind>;

fn get<K: ContainerKind>(ctx: &PrimCtx<'_>, value: Value) -> Option<Container<K>> {
    ctx.container_value::<Container<K>>(ctx.find(value))
        .cloned()
}

fn put<K: ContainerKind>(ctx: &mut PrimCtx<'_>, data: Vec<Value>, ids: [bool; 2]) -> Option<Value> {
    Some(ctx.container(Container::<K>::new(data, ids)))
}

fn variadic(
    db: &mut Database,
    name: &str,
    inputs: impl Fn(usize) -> Vec<SortId>,
    output: SortId,
    f: impl Fn(&mut PrimCtx<'_>, &[Value]) -> Option<Value> + Clone + Send + Sync + 'static,
) {
    for arity in 0..=VARIADIC {
        db.add_primitive(
            name,
            Signature {
                inputs: inputs(arity),
                output,
            },
            f.clone(),
        );
    }
}

fn matching_sorts(db: &Database, want: ContainerSpec, elem: SortId) -> Vec<(SortId, [bool; 2])> {
    db.sorts
        .iter()
        .enumerate()
        .filter_map(|(i, s)| match s.desc {
            SortDesc::Container { spec, elems, ids } if spec == want && elems[0] == elem => {
                Some((SortId::new(i), ids))
            }
            _ => None,
        })
        .collect()
}

#[rustfmt::skip]
fn register_vec(db: &mut Database, c: SortId, [e, _]: [SortId; 2], ids: [bool; 2]) {
    let [i, u] = sorts(db, ["i64", "Unit"]);
    variadic(db, "vec-of", |n| vec![e; n], c, move |ctx, xs| put::<VecKind>(ctx, xs.to_vec(), ids));
    variadic(db, "vec-append", |n| vec![c; n], c, move |ctx, xs| {
        let parts: Option<Vec<_>> = xs.iter().map(|&x| get::<VecKind>(ctx, x).map(|v| v.data)).collect();
        put::<VecKind>(ctx, parts?.concat(), ids)
    });
    prim!(db, "vec-empty", [] -> c, |ctx;| put::<VecKind>(ctx, Vec::new(), ids));
    prim!(db, "vec-push", [c, e] -> c, |ctx; xs: Value, x: Value| {
        let mut d = get::<VecKind>(ctx, xs)?.data;
        d.push(x);
        put::<VecKind>(ctx, d, ids)
    });
    prim!(db, "vec-pop", [c] -> c, |ctx; xs: Value| {
        let mut d = get::<VecKind>(ctx, xs)?.data;
        d.pop();
        put::<VecKind>(ctx, d, ids)
    });
    prim!(db, "vec-length", [c] -> i, |ctx; xs: Value| i64::try_from(get::<VecKind>(ctx, xs)?.data.len()).ok());
    prim!(db, "vec-contains", [c, e] -> u, |ctx; xs: Value, x: Value| get::<VecKind>(ctx, xs)?.data.contains(&x).then_some(()));
    prim!(db, "vec-not-contains", [c, e] -> u, |ctx; xs: Value, x: Value| (!get::<VecKind>(ctx, xs)?.data.contains(&x)).then_some(()));
    prim!(db, "vec-get", [c, i] -> e, |ctx; xs: Value, at: i64| get::<VecKind>(ctx, xs)?.data.get(usize::try_from(at).ok()?).copied());
    prim!(db, "vec-set", [c, i, e] -> c, |ctx; xs: Value, at: i64, x: Value| {
        let mut d = get::<VecKind>(ctx, xs)?.data;
        *d.get_mut(usize::try_from(at).ok()?)? = x;
        put::<VecKind>(ctx, d, ids)
    });
    prim!(db, "vec-remove", [c, i] -> c, |ctx; xs: Value, at: i64| {
        let mut d = get::<VecKind>(ctx, xs)?.data;
        let at = usize::try_from(at).ok().filter(|&at| at < d.len())?;
        d.remove(at);
        put::<VecKind>(ctx, d, ids)
    });
    prim!(db, "vec-slice", [c, i, i] -> c, |ctx; xs: Value, start: i64, end: i64| {
        let d = get::<VecKind>(ctx, xs)?.data;
        let start = usize::try_from(start.max(0)).unwrap_or(d.len()).min(d.len());
        let end = usize::try_from(end.max(0)).unwrap_or(d.len()).min(d.len()).max(start);
        put::<VecKind>(ctx, d[start..end].to_vec(), ids)
    });
    if db.sorts[e.index()].kind == SortKind::Eq {
        prim!(db, "vec-union", [c, c] -> c, |ctx; xs: Value, ys: Value| {
            let (l, r) = (get::<VecKind>(ctx, xs)?.data, get::<VecKind>(ctx, ys)?.data);
            (l.len() == r.len()).then(|| {
                l.into_iter().zip(r).for_each(|(a, b)| ctx.union(a, b));
                xs
            })
        });
    }
    if db.sorts[e.index()].desc == SortDesc::Base(BaseKind::I64) {
        prim!(db, "vec-range", [i] -> c, |ctx; end: i64| {
            put::<VecKind>(ctx, (0..end.max(0)).map(|x| ctx.base(x)).collect(), ids)
        });
    }
    for (set_id, set_ids) in matching_sorts(db, ContainerSpec::Set, e) {
        register_vec_set_pair(db, c, ids, set_id, set_ids);
    }
}

#[rustfmt::skip]
fn register_set(db: &mut Database, c: SortId, [e, _]: [SortId; 2], ids: [bool; 2]) {
    let [i, u] = sorts(db, ["i64", "Unit"]);
    variadic(db, "set-of", |n| vec![e; n], c, move |ctx, xs| put::<SetKind>(ctx, xs.to_vec(), ids));
    prim!(db, "singleton", [e] -> c, |ctx; item: Value| put::<SetKind>(ctx, vec![item], ids));
    prim!(db, "set-empty", [] -> c, |ctx;| put::<SetKind>(ctx, Vec::new(), ids));
    prim!(db, "set-get", [c, i] -> e, |ctx; xs: Value, at: i64| get::<SetKind>(ctx, xs)?.data.get(usize::try_from(at).ok()?).copied());
    prim!(db, "set-index", [c, e] -> i, |ctx; xs: Value, x: Value| {
        get::<SetKind>(ctx, xs)?.data.binary_search(&x).ok().and_then(|p| i64::try_from(p).ok())
    });
    prim!(db, "set-insert", [c, e] -> c, |ctx; xs: Value, x: Value| put::<SetKind>(ctx, [get::<SetKind>(ctx, xs)?.data, vec![x]].concat(), ids));
    prim!(db, "set-remove", [c, e] -> c, |ctx; xs: Value, x: Value| {
        let mut d = get::<SetKind>(ctx, xs)?.data;
        d.retain(|&y| y != x);
        put::<SetKind>(ctx, d, ids)
    });
    for name in ["set-length", "cardinality"] {
        prim!(db, name, [c] -> i, |ctx; xs: Value| i64::try_from(get::<SetKind>(ctx, xs)?.data.len()).ok());
    }
    prim!(db, "set-contains", [c, e] -> u, |ctx; xs: Value, x: Value| get::<SetKind>(ctx, xs)?.data.binary_search(&x).ok().map(|_| ()));
    prim!(db, "set-not-contains", [c, e] -> u, |ctx; xs: Value, x: Value| get::<SetKind>(ctx, xs)?.data.binary_search(&x).err().map(|_| ()));
    prim!(db, "set-union", [c, c] -> c, |ctx; xs: Value, ys: Value| put::<SetKind>(ctx, [get::<SetKind>(ctx, xs)?.data, get::<SetKind>(ctx, ys)?.data].concat(), ids));
    for (name, keep) in [("set-diff", false), ("set-intersect", true)] {
        prim!(db, name, [c, c] -> c, |ctx; xs: Value, ys: Value| {
            let (mut d, other) = (get::<SetKind>(ctx, xs)?.data, get::<SetKind>(ctx, ys)?.data);
            d.retain(|x| other.binary_search(x).is_ok() == keep);
            put::<SetKind>(ctx, d, ids)
        });
    }
    for (vec_id, vec_ids) in matching_sorts(db, ContainerSpec::Vec, e) {
        register_vec_set_pair(db, vec_id, vec_ids, c, ids);
    }
}

#[rustfmt::skip]
fn register_vec_set_pair(db: &mut Database, v: SortId, v_ids: [bool; 2], s: SortId, s_ids: [bool; 2]) {
    prim!(db, "set-to-vec", [s] -> v, |ctx; xs: Value| put::<VecKind>(ctx, get::<SetKind>(ctx, xs)?.data, v_ids));
    prim!(db, "vec-to-set", [v] -> s, |ctx; xs: Value| put::<SetKind>(ctx, get::<VecKind>(ctx, xs)?.data, s_ids));
    prim!(db, "vec-filter-not", [v, s] -> v, |ctx; xs: Value, drop: Value| {
        let (mut d, drop) = (get::<VecKind>(ctx, xs)?.data, get::<SetKind>(ctx, drop)?.data);
        d.retain(|x| drop.binary_search(x).is_err());
        put::<VecKind>(ctx, d, v_ids)
    });
}

fn pairs(map: &MapContainer) -> impl Iterator<Item = (Value, Value)> + '_ {
    map.data.chunks(2).map(|kv| (kv[0], kv[1]))
}

fn ordered_entries(ctx: &PrimCtx<'_>, map: &MapContainer, by_i64: bool) -> Vec<(Value, Value)> {
    let mut entries: Vec<_> = pairs(map).collect();
    if by_i64 {
        entries.sort_by_key(|&(k, _)| ctx.base_value::<i64>(k));
    }
    entries
}

#[rustfmt::skip]
fn register_map(db: &mut Database, c: SortId, [k, v]: [SortId; 2], ids: [bool; 2]) {
    let [i, u] = sorts(db, ["i64", "Unit"]);
    for n in 0..=VARIADIC / 2 {
        db.add_primitive("map-of", Signature { inputs: [k, v].repeat(n), output: c }, move |ctx, kvs| {
            put::<MapKind>(ctx, kvs.to_vec(), ids)
        });
    }
    prim!(db, "map-empty", [] -> c, |ctx;| put::<MapKind>(ctx, Vec::new(), ids));
    prim!(db, "map-get", [c, k] -> v, |ctx; xs: Value, key: Value| pairs(&get::<MapKind>(ctx, xs)?).find(|kv| kv.0 == key).map(|kv| kv.1));
    prim!(db, "map-insert", [c, k, v] -> c, |ctx; xs: Value, key: Value, val: Value| put::<MapKind>(ctx, [get::<MapKind>(ctx, xs)?.data, vec![key, val]].concat(), ids));
    prim!(db, "map-remove", [c, k] -> c, |ctx; xs: Value, key: Value| {
        put::<MapKind>(ctx, pairs(&get::<MapKind>(ctx, xs)?).filter(|kv| kv.0 != key).flat_map(|kv| [kv.0, kv.1]).collect(), ids)
    });
    prim!(db, "map-union", [c, c] -> c, |ctx; xs: Value, ys: Value| put::<MapKind>(ctx, [get::<MapKind>(ctx, xs)?.data, get::<MapKind>(ctx, ys)?.data].concat(), ids));
    prim!(db, "map-length", [c] -> i, |ctx; xs: Value| i64::try_from(get::<MapKind>(ctx, xs)?.data.len() / 2).ok());
    prim!(db, "map-contains", [c, k] -> u, |ctx; xs: Value, key: Value| pairs(&get::<MapKind>(ctx, xs)?).any(|kv| kv.0 == key).then_some(()));
    prim!(db, "map-not-contains", [c, k] -> u, |ctx; xs: Value, key: Value| (!pairs(&get::<MapKind>(ctx, xs)?).any(|kv| kv.0 == key)).then_some(()));

    let key_i64 = db.sorts[k.index()].desc == SortDesc::Base(BaseKind::I64);
    if let SortDesc::Container { spec: ContainerSpec::Set, elems, ids: set_ids } = db.sorts[v.index()].desc {
        let elem = elems[0];
        prim!(db, "map-union-sets", [c, c] -> c, |ctx; xs: Value, ys: Value| {
            let mut by_key: HashMap<Value, Vec<Value>, FxBuildHasher> = HashMap::default();
            for mv in [xs, ys] {
                for (ek, sv) in pairs(&get::<MapKind>(ctx, mv)?) {
                    by_key.entry(ek).or_default().extend(get::<SetKind>(ctx, sv)?.data);
                }
            }
            let mut out = Vec::with_capacity(by_key.len() * 2);
            for (ek, elems) in by_key {
                out.extend([ek, put::<SetKind>(ctx, elems, set_ids)?]);
            }
            put::<MapKind>(ctx, out, ids)
        });
        prim!(db, "map-sets-index", [c, k, elem] -> i, |ctx; xs: Value, key: Value, target: Value| {
            let mut offset = 0usize;
            ordered_entries(ctx, &get::<MapKind>(ctx, xs)?, key_i64).into_iter().find_map(|(ek, sv)| {
                let d = get::<SetKind>(ctx, sv)?.data;
                if ek == key {
                    i64::try_from(offset + d.binary_search(&target).ok()?).ok()
                } else {
                    offset += d.len();
                    None
                }
            })
        });
        prim!(db, "map-sets-total", [c] -> i, |ctx; xs: Value| {
            let total: Option<usize> = pairs(&get::<MapKind>(ctx, xs)?).map(|(_, sv)| Some(get::<SetKind>(ctx, sv)?.data.len())).sum();
            i64::try_from(total?).ok()
        });
        prim!(db, "map-sets-get", [c, i] -> elem, |ctx; xs: Value, at: i64| {
            let mut idx = usize::try_from(at).ok()?;
            ordered_entries(ctx, &get::<MapKind>(ctx, xs)?, key_i64).into_iter().find_map(|(_, sv)| {
                let d = get::<SetKind>(ctx, sv)?.data;
                if idx < d.len() { Some(d[idx]) } else { idx -= d.len(); None }
            })
        });
    }
    if key_i64 && db.sorts[v.index()].desc == SortDesc::Base(BaseKind::I64) {
        prim!(db, "map-prefix-sum", [c, i] -> i, |ctx; xs: Value, limit: i64| {
            pairs(&get::<MapKind>(ctx, xs)?).filter(|&(k, _)| ctx.base_value::<i64>(k) < limit)
                .try_fold(0i64, |s, (_, v)| s.checked_add(ctx.base_value::<i64>(v)))
        });
        prim!(db, "map-sum", [c] -> i, |ctx; xs: Value| {
            pairs(&get::<MapKind>(ctx, xs)?)
                .try_fold(0i64, |s, (_, v)| s.checked_add(ctx.base_value::<i64>(v)))
        });
    }
    if let SortDesc::Container { spec: ContainerSpec::Vec, elems, ids: vec_ids } = db.sorts[v.index()].desc
        && elems[0] == k
    {
        prim!(db, "dag-postorder", [v, c] -> v, |ctx; roots: Value, edges: Value| {
            let roots = get::<VecKind>(ctx, roots)?.data;
            let mut adj: HashMap<Value, Vec<Value>, FxBuildHasher> = HashMap::default();
            for (node, deps) in pairs(&get::<MapKind>(ctx, edges)?) {
                adj.insert(node, get::<VecKind>(ctx, deps)?.data);
            }
            let (mut state, mut out) = (HashMap::<Value, u8, FxBuildHasher>::default(), Vec::new());
            for root in roots {
                if state.get(&root) == Some(&2) { continue; }
                let mut stack = vec![(root, 0usize)];
                state.insert(root, 1);
                while let Some((node, idx)) = stack.last_mut() {
                    let cur = *node;
                    if let Some(dep) = adj.get(&cur).and_then(|d| d.get(*idx).copied()) {
                        *idx += 1;
                        match state.get(&dep).copied() {
                            Some(2) => {}
                            Some(1) => return None,
                            _ => { state.insert(dep, 1); stack.push((dep, 0)); }
                        }
                    } else {
                        stack.pop();
                        state.insert(cur, 2);
                        out.push(cur);
                    }
                }
            }
            put::<VecKind>(ctx, out, vec_ids)
        });
    }
}

#[rustfmt::skip]
fn register_pair(db: &mut Database, c: SortId, [k, v]: [SortId; 2], ids: [bool; 2]) {
    prim!(db, "pair", [k, v] -> c, |ctx; x: Value, y: Value| put::<PairKind>(ctx, vec![x, y], ids));
    prim!(db, "pair-first", [c] -> k, |ctx; xs: Value| Some(get::<PairKind>(ctx, xs)?.data[0]));
    prim!(db, "pair-second", [c] -> v, |ctx; xs: Value| Some(get::<PairKind>(ctx, xs)?.data[1]));
}

pub(crate) fn register_container_spec(
    db: &mut Database,
    name: &str,
    spec: ContainerSpec,
    elements: &[SortId],
) -> Result<SortId, Error> {
    match spec {
        ContainerSpec::Vec => db.add_container_sort::<VecKind>(name, elements),
        ContainerSpec::Set => db.add_container_sort::<SetKind>(name, elements),
        ContainerSpec::Map => db.add_container_sort::<MapKind>(name, elements),
        ContainerSpec::Pair => db.add_container_sort::<PairKind>(name, elements),
    }
}

impl Database {
    /// Declare a container sort of kind `K` over `elements` and register its primitives.
    pub fn add_container_sort<K: ContainerKind>(
        &mut self,
        name: &str,
        elements: &[SortId],
    ) -> Result<SortId, Error> {
        let spec = ContainerSpec::from_code(K::SPEC_CODE).expect("valid container spec");
        let arity = spec.arity();
        if elements.len() != arity {
            return Err(Error::Arity {
                table: name.to_owned(),
                expected: arity,
                found: elements.len(),
            });
        }
        let elems = [elements[0], elements[arity - 1]];
        let ids = [
            self.sorts[elems[0].index()].desc.holds_ids(),
            self.sorts[elems[1].index()].desc.holds_ids(),
        ];
        let id = self.push_sort(
            name,
            SortKind::container::<Container<K>>(),
            SortDesc::Container { spec, elems, ids },
        );
        match spec {
            ContainerSpec::Vec => register_vec(self, id, elems, ids),
            ContainerSpec::Set => register_set(self, id, elems, ids),
            ContainerSpec::Map => register_map(self, id, elems, ids),
            ContainerSpec::Pair => register_pair(self, id, elems, ids),
        }
        super::register_generic(self, id);
        Ok(id)
    }
}
