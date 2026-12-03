// Copyright (c) 2025 egraphs-good
// SPDX-License-Identifier: MIT
// Adapted from egglog 4b5686be, core-relations/src/containers/mod.rs. See libs/egglog/LICENSE-MIT.

use std::any::{Any, TypeId};
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

use tir_adt::FxBuildHasher;

use super::Value;
use super::uf::UnionFind;

/// A hash-consed container whose ids share the union-find with e-classes.
pub trait ContainerValue: Hash + Eq + Clone + Send + Sync + 'static {
    fn rebuild_contents(&mut self, find: &dyn Fn(Value) -> Value) -> bool;
    fn iter(&self) -> impl Iterator<Item = Value> + '_;
}

trait Env: Any + Send + Sync {
    fn as_any(&self) -> &dyn Any;
    fn as_any_mut(&mut self) -> &mut dyn Any;
    fn clone_box(&self) -> Box<dyn Env>;
    fn rebuild(&mut self, uf: &mut UnionFind, dirty: &mut Vec<u32>);
    fn holding(&self, ids: &HashSet<u32, FxBuildHasher>, out: &mut Vec<u32>);
}

#[derive(Clone)]
struct ContainerEnv<C> {
    ids: HashMap<C, Value, FxBuildHasher>,
    values: HashMap<Value, C, FxBuildHasher>,
}

impl<C: ContainerValue> ContainerEnv<C> {
    fn intern(&mut self, container: C, uf: &mut UnionFind) -> Value {
        if let Some(&id) = self.ids.get(&container) {
            return id;
        }
        let id = Value::new(uf.fresh());
        self.values.insert(id, container.clone());
        self.ids.insert(container, id);
        id
    }
}

impl<C: ContainerValue> Env for ContainerEnv<C> {
    fn as_any(&self) -> &dyn Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn Any {
        self
    }
    fn clone_box(&self) -> Box<dyn Env> {
        Box::new(self.clone())
    }
    fn rebuild(&mut self, uf: &mut UnionFind, dirty: &mut Vec<u32>) {
        let moved: Vec<(C, Value)> = self
            .ids
            .extract_if(|c, id| !uf.is_root(id.raw()) || c.iter().any(|v| !uf.is_root(v.raw())))
            .collect();
        for (mut container, old) in moved {
            self.values.remove(&old);
            let id = uf.find(old.raw());
            let changed = container.rebuild_contents(&|v| Value::new(uf.find(v.raw())));
            match self.ids.entry(container) {
                Entry::Occupied(mut e) => {
                    let other = *e.get();
                    let root = Value::new(uf.union(other.raw(), id));
                    if changed && root == old {
                        dirty.push(root.raw());
                    }
                    if root != other {
                        let val = self.values.remove(&other).expect("both maps agree");
                        self.values.insert(root, val);
                        e.insert(root);
                    }
                }
                Entry::Vacant(e) => {
                    if changed && id == old.raw() {
                        dirty.push(id);
                    }
                    self.values.insert(Value::new(id), e.key().clone());
                    e.insert(Value::new(id));
                }
            }
        }
    }
    fn holding(&self, ids: &HashSet<u32, FxBuildHasher>, out: &mut Vec<u32>) {
        out.extend(
            self.ids
                .iter()
                .filter(|(c, _)| c.iter().any(|v| ids.contains(&v.raw())))
                .map(|(_, id)| id.raw()),
        );
    }
}

/// The containers of a [`Database`](crate::Database), hash-consed per type.
#[derive(Default)]
pub struct ContainerValues {
    types: HashMap<TypeId, usize, FxBuildHasher>,
    envs: Vec<Box<dyn Env>>,
}

impl Clone for ContainerValues {
    fn clone(&self) -> Self {
        Self {
            types: self.types.clone(),
            envs: self.envs.iter().map(|e| e.clone_box()).collect(),
        }
    }
}

impl ContainerValues {
    pub(crate) fn intern<C: ContainerValue>(&mut self, container: C, uf: &mut UnionFind) -> Value {
        let at = *self.types.entry(TypeId::of::<C>()).or_insert_with(|| {
            self.envs.push(Box::new(ContainerEnv::<C> {
                ids: HashMap::default(),
                values: HashMap::default(),
            }));
            self.envs.len() - 1
        });
        self.envs[at]
            .as_any_mut()
            .downcast_mut::<ContainerEnv<C>>()
            .expect("one env per type")
            .intern(container, uf)
    }

    pub fn get_val<C: ContainerValue>(&self, id: Value) -> Option<&C> {
        let env = self.envs[*self.types.get(&TypeId::of::<C>())?].as_any();
        env.downcast_ref::<ContainerEnv<C>>()?.values.get(&id)
    }

    pub(crate) fn holding(&self, ids: &[u32], find: &dyn Fn(u32) -> u32) -> Vec<u32> {
        let mut seen: HashSet<u32, FxBuildHasher> = ids.iter().copied().collect();
        let (mut frontier, mut affected) = (ids.to_vec(), ids.to_vec());
        while !frontier.is_empty() {
            let batch = frontier.drain(..).collect();
            for env in &self.envs {
                env.holding(&batch, &mut frontier);
            }
            let roots: Vec<u32> = frontier.iter().map(|&id| find(id)).collect();
            frontier.extend(roots);
            frontier.retain(|id| seen.insert(*id));
            affected.extend_from_slice(&frontier);
        }
        affected
    }

    pub(crate) fn rebuild(&mut self, uf: &mut UnionFind) -> Vec<u32> {
        let mut dirty = Vec::new();
        for env in &mut self.envs {
            env.rebuild(uf, &mut dirty);
        }
        self.holding(&dirty, &|id| uf.find(id))
    }
}
