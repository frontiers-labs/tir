use tir_adt::simd::{and_words, hash_rows, select_moved};

use super::database::PrimCtx;
use super::table::Table;
use super::{Database, Error, Merge, TableId, TableKind, Value};

pub(crate) struct Delta {
    pub(crate) columns: Vec<Vec<u32>>,
    pub(crate) subsumed: Vec<bool>,
}

impl Database {
    /// Bring every table back to canonical form after unions, canonicalizing
    /// containers alongside, then start a new timestamp.
    pub fn rebuild(&mut self) -> Result<(), Error> {
        loop {
            while !self.pending.is_empty() {
                for (table, row) in std::mem::take(&mut self.pending) {
                    self.insert(table, &row)?;
                }
            }
            self.predicted.clear();
            if self.uf.unions() == 0 {
                break;
            }
            let _ = self.uf.take_moved();
            let dirty = self.containers.rebuild(&mut self.uf);
            let mut marked = Vec::new();
            let map = if dirty.is_empty() {
                self.uf.parents()
            } else {
                marked.extend_from_slice(self.uf.parents());
                for id in dirty {
                    marked[id as usize] = u32::MAX;
                }
                &marked
            };
            let mut hits = Vec::new();
            let deltas: Vec<Delta> = self
                .tables
                .iter_mut()
                .map(|t| take_moved(t, map, &mut hits))
                .collect();
            for (i, mut delta) in deltas.into_iter().enumerate() {
                self.apply(TableId::new(i), &mut delta)?;
            }
        }
        self.now += 1;
        for (_, db) in self.colors.forks.iter_mut().flatten() {
            db.rebuild()?;
        }
        Ok(())
    }

    pub(crate) fn apply(&mut self, table: TableId, delta: &mut Delta) -> Result<(), Error> {
        if delta.subsumed.is_empty() {
            self.tables[table.index()].maybe_compact();
            return Ok(());
        }
        let schema = &self.tables[table.index()].schema;
        for &col in &schema.ids {
            for cell in &mut delta.columns[col] {
                *cell = self.uf.find(*cell);
            }
        }
        let mut hashes = vec![0; delta.subsumed.len()];
        let keys: Vec<&[u32]> = delta.columns[..schema.keys]
            .iter()
            .map(Vec::as_slice)
            .collect();
        hash_rows(&keys, &mut hashes);
        let mut row = Vec::with_capacity(delta.columns.len());
        for (i, (&hash, &sub)) in hashes.iter().zip(&delta.subsumed).enumerate() {
            row.clear();
            row.extend(delta.columns.iter().map(|c| c[i]));
            self.apply_row(table, &row, hash, sub)?;
        }
        self.tables[table.index()].maybe_compact();
        Ok(())
    }

    pub(crate) fn apply_row(
        &mut self,
        t: TableId,
        row: &[u32],
        hash: u32,
        subsumed: bool,
    ) -> Result<(), Error> {
        let now = self.now;
        let table = &mut self.tables[t.index()];
        let keys = table.schema.keys;
        let Some(at) = table.find(&row[..keys], hash) else {
            table.check_unique_keys(row)?;
            table.push(row, hash, now, subsumed);
            return Ok(());
        };
        let subsumed = subsumed || table.is_subsumed(at);
        let merged = if keys == row.len() {
            None
        } else {
            let mut old = table.cell(at, keys);
            if table.schema.ids.contains(&keys) {
                old = self.uf.find(old);
            }
            let (old, new) = (Value::new(old), Value::new(row[keys]));
            let eager = matches!(
                table.schema.merge,
                Some(Merge::Prim(..) | Merge::Const(_) | Merge::Function(..))
            );
            Some(if old == new && !eager {
                old
            } else {
                let mut ctx = self.ctx();
                let s = &ctx.tables[t.index()].schema;
                let merge = s.merge.as_ref().expect("a function has a merge");
                eval(merge, &mut ctx, old, new).ok_or_else(|| Error::Conflict {
                    table: s.name.clone(),
                    old,
                    new,
                })?
            })
        };
        let table = &mut self.tables[t.index()];
        match merged {
            Some(m) if m.raw() != table.cell(at, keys) => {
                table.kill(at);
                let mut row = row.to_vec();
                row[keys] = m.raw();
                table.push(&row, hash, now, subsumed);
            }
            _ if subsumed => table.subsume(at),
            _ => {}
        }
        Ok(())
    }

    /// The output for `key`. A constructor gives a missing key a fresh id and
    /// a relation adds the missing row; a function uses its default or fails.
    pub fn entry(&mut self, table: TableId, key: &[Value]) -> Result<Value, Error> {
        let s = &self.tables[table.index()].schema;
        let (name, kind, keys) = (s.name.clone(), s.kind, s.keys);
        if key.len() != keys {
            return Err(Error::Arity {
                table: name,
                expected: keys,
                found: key.len(),
            });
        }
        if let Some(value) = self.lookup(table, key) {
            return Ok(value);
        }
        let out = match kind {
            TableKind::Function => self.tables[table.index()]
                .schema
                .default
                .ok_or(Error::Missing { table: name })?,
            TableKind::Relation => return self.insert(table, key).map(|()| Value::new(0)),
            TableKind::Constructor => Value::new(self.uf.fresh()),
        };
        self.insert(table, &[key, &[out]].concat())?;
        Ok(out)
    }

    pub(crate) fn changes(&self) -> u64 {
        self.uf.revision() + self.tables.iter().map(Table::version).sum::<u64>()
    }
}

fn eval(merge: &Merge, ctx: &mut PrimCtx<'_>, old: Value, new: Value) -> Option<Value> {
    let args_of = |args: &[Merge], ctx: &mut PrimCtx<'_>| -> Option<Vec<Value>> {
        args.iter().map(|a| eval(a, ctx, old, new)).collect()
    };
    match merge {
        Merge::AssertEq => (old == new).then_some(old),
        Merge::Union => Some(Value::new(ctx.uf.union(old.raw(), new.raw()))),
        Merge::Old => Some(old),
        Merge::New => Some(new),
        Merge::Const(v) => Some(*v),
        Merge::Prim(p, args) => {
            let vals = args_of(args, ctx)?;
            ctx.call(*p, &vals)
        }
        Merge::Function(t, args) => {
            let key = args_of(args, ctx)?;
            ctx.entry(*t, &key)
        }
    }
}

pub(crate) fn take_moved(table: &mut Table, map: &[u32], hits: &mut Vec<u32>) -> Delta {
    let mut marked = vec![0u64; table.len().div_ceil(64)];
    for &col in &table.schema.ids {
        hits.clear();
        select_moved(&table.columns[col], map, hits);
        for &row in hits.iter() {
            marked[row as usize / 64] |= 1 << (row % 64);
        }
    }
    and_words(&mut marked, table.live());
    let mut moved = Vec::new();
    for (word, &bits) in marked.iter().enumerate() {
        let mut bits = bits;
        while bits != 0 {
            moved.push((word * 64) as u32 + bits.trailing_zeros());
            bits &= bits - 1;
        }
    }
    let delta = Delta {
        columns: table
            .columns
            .iter()
            .map(|c| moved.iter().map(|&r| c[r as usize]).collect())
            .collect(),
        subsumed: moved.iter().map(|&r| table.is_subsumed(r)).collect(),
    };
    let mut hashes = vec![0; moved.len()];
    let keys: Vec<&[u32]> = delta.columns[..table.schema.keys]
        .iter()
        .map(Vec::as_slice)
        .collect();
    hash_rows(&keys, &mut hashes);
    for (&row, &hash) in moved.iter().zip(&hashes) {
        table.remove(row, hash);
    }
    delta
}
