use crate::node::{Partition, Table};
use crate::types::{CtorId, Error, MergePolicy, RowId, Type};
use crate::uf::UnionFind;

/// Allocates a fresh singleton e-class ID in `table`.
#[inline]
pub fn make_node(table: &mut Table) -> u32 {
    table.uf.make_set()
}

/// Finds the canonical e-class root of `id` in `table`.
#[inline]
pub fn find(table: &Table, id: u32) -> u32 {
    table.uf.find(id)
}

/// Unions two e-classes in `table` (min-root invariant `parent[hi] = lo`).
#[inline]
pub fn union(table: &mut Table, a: u32, b: u32) -> u32 {
    table.uf.union(a, b)
}

/// Vectorized batch `find`: replaces every ID in `ids` with its canonical root.
#[inline]
pub fn find_batch(table: &Table, ids: &mut [u32]) {
    table.uf.find_batch(ids);
}

/// Vectorized batch `union`: merges all `(lhs[i], rhs[i])` pairs via SIMD conflict detection.
#[inline]
pub fn union_batch(table: &mut Table, lhs: &[u32], rhs: &[u32]) -> bool {
    table.uf.union_batch(lhs, rhs)
}

/// Point lookup in `table`'s `ctor` partition by `HashCons::Key` columns.
pub fn lookup(table: &Table, ctor: CtorId, keys: &[u32]) -> Result<Option<RowId>, Error> {
    let part = table.partition(ctor)?;
    if keys.len() != part.key_cols.len() {
        return Ok(None);
    }
    if let Some((a, b)) = part.schema.commutative
        && keys[a] > keys[b]
    {
        let mut canon = keys.to_vec();
        canon.swap(a, b);
        let hash = tir_adt::simd::hash_row(&canon);
        return Ok(part.hash_index.find(hash, &canon, &part.key_cols));
    }
    let hash = tir_adt::simd::hash_row(keys);
    Ok(part.hash_index.find(hash, keys, &part.key_cols))
}

/// Inserts or hash-cons merges a row into `table`'s `ctor` partition.
///
/// Returns `(row_id, output_value)`. For constructor partitions (`out_type == Some(Type::Node)`),
/// passing `out = None` allocates a fresh e-class on miss and returns the canonical e-class on hit.
pub fn insert(
    table: &mut Table,
    ctor: CtorId,
    keys: &[u32],
    out: Option<u32>,
    payload: &[u32],
) -> Result<(RowId, u32), Error> {
    let (row, val, _) = insert_tracked(table, ctor, keys, out, payload)?;
    Ok((row, val))
}

pub(crate) fn insert_tracked(
    table: &mut Table,
    ctor: CtorId,
    keys: &[u32],
    out: Option<u32>,
    payload: &[u32],
) -> Result<(RowId, u32, bool), Error> {
    let idx = ctor.0 as usize;
    if idx >= table.partitions.len() {
        return Err(Error::UnknownCtor(ctor));
    }
    let ts = table.timestamp;
    let part = &mut table.partitions[idx];
    let uf = &mut table.uf;
    let res = insert_into_partition(part, uf, keys, out, payload, ts)?;
    if res.2 && !table.refinements.is_empty() {
        table.refinements.dirty = true;
    }
    Ok(res)
}

/// Restores congruence closure and refinement closure across `table`'s union-find,
/// refinement graph, node containers, and partitions.
///
/// Repeats until no new IDs are displaced and no refinement SCC or monotonicity edge
/// is discovered. Returns `true` if any canonicalization, union, or refinement occurred.
pub fn rebuild(table: &mut Table) -> Result<bool, Error> {
    let mut any_work = false;
    let mut scratch = Vec::new();

    loop {
        let uf_changed = !table.uf.flatten().is_empty();
        if uf_changed {
            any_work = true;
            table.timestamp = table.timestamp.saturating_add(1);

            let uf_flat = table.uf.flat();
            let (list_remap, lists_changed) = table.node_lists.rebuild(uf_flat);
            let (opt_remap, opts_changed) = table.node_options.rebuild(uf_flat);

            let list_map = lists_changed.then_some(list_remap.as_slice());
            let opt_map = opts_changed.then_some(opt_remap.as_slice());
            let ts = table.timestamp;

            for part in &mut table.partitions {
                rebuild_partition(part, &mut table.uf, list_map, opt_map, ts, &mut scratch)?;
            }
        }

        let refine_changed = if uf_changed || table.refinements.dirty {
            crate::ops::refine::close_refinements(table)
        } else {
            false
        };
        if refine_changed {
            any_work = true;
        }

        if !table.uf.is_dirty() && !table.refinements.dirty {
            break;
        }
    }

    Ok(any_work)
}

fn insert_into_partition(
    part: &mut Partition,
    uf: &mut UnionFind,
    keys: &[u32],
    out: Option<u32>,
    payload: &[u32],
    ts: u32,
) -> Result<(RowId, u32, bool), Error> {
    if keys.len() != part.key_cols.len() {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: part.key_cols.len(),
            got: keys.len(),
        });
    }
    if payload.len() != part.payload_cols.len() {
        return Err(Error::PayloadArityMismatch {
            ctor: part.schema.name.clone(),
            expected: part.payload_cols.len(),
            got: payload.len(),
        });
    }

    // Canonicalize commutative key pair on insert (`key[a] <= key[b]`).
    let mut swapped_buf = Vec::new();
    let canon_keys: &[u32] = if let Some((a, b)) = part.schema.commutative
        && keys[a] > keys[b]
    {
        swapped_buf.extend_from_slice(keys);
        swapped_buf.swap(a, b);
        &swapped_buf
    } else {
        keys
    };

    let hash = tir_adt::simd::hash_row(canon_keys);
    if let Some(existing) = part.hash_index.find(hash, canon_keys, &part.key_cols) {
        let changed = merge_into_existing(part, uf, existing, out, payload, ts)?;
        let out_val = part.output(existing).unwrap_or(0);
        return Ok((existing, out_val, changed));
    }

    let row_id = RowId(part.live.len() as u32);
    for (col, &k) in part.key_cols.iter_mut().zip(canon_keys.iter()) {
        col.push(k);
    }
    let out_val = match (part.schema.out_type, out) {
        (Some(_), Some(v)) => {
            part.out_col.push(v);
            v
        }
        (Some(Type::Node), None) => {
            let fresh = uf.make_set();
            part.out_col.push(fresh);
            fresh
        }
        (Some(_), None) => {
            part.out_col.push(0);
            0
        }
        (None, _) => 0,
    };
    for (col, &p) in part.payload_cols.iter_mut().zip(payload.iter()) {
        col.push(p);
    }
    part.timestamp.push(ts);
    part.live.push(1);
    part.live_count += 1;

    let _ = part.hash_index.insert_or_find(hash, row_id, &part.key_cols);
    part.trie_dirty = true;
    Ok((row_id, out_val, true))
}

fn merge_into_existing(
    part: &mut Partition,
    uf: &mut UnionFind,
    row: RowId,
    incoming_out: Option<u32>,
    incoming_payload: &[u32],
    ts: u32,
) -> Result<bool, Error> {
    let r = row.0 as usize;
    let mut changed = false;

    if let (Some(out_ty), Some(new_out)) = (part.schema.out_type, incoming_out) {
        let old_out = part.out_col[r];
        if out_ty.is_eq() {
            if old_out != new_out {
                let root = uf.union(old_out, new_out);
                if root != old_out {
                    part.out_col[r] = root;
                    part.trie_dirty = true;
                    changed = true;
                }
            }
        } else {
            let mut merged = [old_out];
            if apply_merge(
                &part.schema.merge,
                &part.schema.name,
                &[old_out],
                &[new_out],
                &mut merged,
            )? {
                part.out_col[r] = merged[0];
                part.trie_dirty = true;
                changed = true;
            }
        }
    }

    if !part.payload_cols.is_empty() {
        let old_buf: Vec<u32> = part.payload_cols.iter().map(|c| c[r]).collect();
        let mut merged = old_buf.clone();
        if apply_merge(
            &part.schema.merge,
            &part.schema.name,
            &old_buf,
            incoming_payload,
            &mut merged,
        )? {
            for (col, &v) in part.payload_cols.iter_mut().zip(merged.iter()) {
                col[r] = v;
            }
            changed = true;
        }
    }

    if changed {
        part.timestamp[r] = ts;
    }
    Ok(changed)
}

fn rebuild_partition(
    part: &mut Partition,
    uf: &mut UnionFind,
    list_map: Option<&[u32]>,
    opt_map: Option<&[u32]>,
    ts: u32,
    scratch: &mut Vec<u32>,
) -> Result<bool, Error> {
    if part.live_count == 0 {
        return Ok(false);
    }

    let mut key_changed = false;
    for (col_idx, &ty) in part.schema.key_types.iter().enumerate() {
        let moved = match ty {
            Type::Node => uf.canonicalize_column(&mut part.key_cols[col_idx], &part.live),
            Type::NodeList => list_map.is_some_and(|m| {
                canonicalize_slice(&mut part.key_cols[col_idx], &part.live, m, scratch)
            }),
            Type::NodeOption => opt_map.is_some_and(|m| {
                canonicalize_slice(&mut part.key_cols[col_idx], &part.live, m, scratch)
            }),
            _ => false,
        };
        key_changed |= moved;
    }

    let out_changed =
        match part.schema.out_type {
            Some(Type::Node) => uf.canonicalize_column(&mut part.out_col, &part.live),
            Some(Type::NodeList) => list_map
                .is_some_and(|m| canonicalize_slice(&mut part.out_col, &part.live, m, scratch)),
            Some(Type::NodeOption) => opt_map
                .is_some_and(|m| canonicalize_slice(&mut part.out_col, &part.live, m, scratch)),
            _ => false,
        };

    for (col_idx, &ty) in part.schema.payload_types.iter().enumerate() {
        match ty {
            Type::Node => {
                uf.canonicalize_column(&mut part.payload_cols[col_idx], &part.live);
            }
            Type::NodeList => {
                if let Some(m) = list_map {
                    canonicalize_slice(&mut part.payload_cols[col_idx], &part.live, m, scratch);
                }
            }
            Type::NodeOption => {
                if let Some(m) = opt_map {
                    canonicalize_slice(&mut part.payload_cols[col_idx], &part.live, m, scratch);
                }
            }
            _ => {}
        }
    }

    if let Some((a, b)) = part.schema.commutative {
        let (left, right) = part.key_cols.split_at_mut(b);
        let col_a = &mut left[a];
        let col_b = &mut right[0];
        for i in 0..part.live.len() {
            if part.live[i] != 0 && col_a[i] > col_b[i] {
                std::mem::swap(&mut col_a[i], &mut col_b[i]);
                key_changed = true;
            }
        }
    }

    if key_changed {
        rehash_and_dedup(part, uf, ts)?;
    }

    if key_changed || out_changed {
        part.trie_dirty = true;
        Ok(true)
    } else {
        Ok(false)
    }
}

fn rehash_and_dedup(part: &mut Partition, uf: &mut UnionFind, ts: u32) -> Result<(), Error> {
    let raw_len = part.live.len();
    let mut hashes = vec![0u32; raw_len];
    if !part.key_cols.is_empty() {
        let key_slices: Vec<&[u32]> = part.key_cols.iter().map(Vec::as_slice).collect();
        tir_adt::simd::hash_rows(&key_slices, &mut hashes);
    } else {
        hashes.fill(tir_adt::simd::hash_row(&[]));
    }

    part.hash_index.clear();
    for i in 0..raw_len {
        if part.live[i] == 0 {
            continue;
        }
        let row = RowId(i as u32);
        if let Err(winner) = part
            .hash_index
            .insert_or_find(hashes[i], row, &part.key_cols)
        {
            let loser_out = part.output(row);
            let loser_payload: Vec<u32> = part.payload_cols.iter().map(|c| c[i]).collect();
            part.live[i] = 0;
            part.live_count -= 1;
            merge_into_existing(part, uf, winner, loser_out, &loser_payload, ts)?;
        }
    }
    Ok(())
}

fn canonicalize_slice(
    column: &mut [u32],
    live: &[u8],
    map: &[u32],
    scratch: &mut Vec<u32>,
) -> bool {
    if column.is_empty() || map.is_empty() {
        return false;
    }
    scratch.clear();
    tir_adt::simd::select_moved(column, map, scratch);
    let mut changed = false;
    for &idx in scratch.iter() {
        let i = idx as usize;
        if live[i] == 0 {
            continue;
        }
        let cell = column[i];
        if (cell as usize) < map.len() {
            let mapped = map[cell as usize];
            if mapped != cell {
                column[i] = mapped;
                changed = true;
            }
        }
    }
    changed
}

fn apply_merge(
    policy: &MergePolicy,
    ctor_name: &str,
    old: &[u32],
    new: &[u32],
    out: &mut [u32],
) -> Result<bool, Error> {
    if old == new {
        return Ok(false);
    }
    match policy {
        MergePolicy::Old => Ok(false),
        MergePolicy::New => {
            out.copy_from_slice(new);
            Ok(true)
        }
        MergePolicy::AssertEq => Err(Error::MergeConflict {
            ctor: ctor_name.to_owned(),
        }),
        MergePolicy::Min => {
            let mut changed = false;
            for ((dst, &o), &n) in out.iter_mut().zip(old.iter()).zip(new.iter()) {
                let m = o.min(n);
                *dst = m;
                changed |= m != o;
            }
            Ok(changed)
        }
        MergePolicy::Max => {
            let mut changed = false;
            for ((dst, &o), &n) in out.iter_mut().zip(old.iter()).zip(new.iter()) {
                let m = o.max(n);
                *dst = m;
                changed |= m != o;
            }
            Ok(changed)
        }
        MergePolicy::Custom(f) => Ok(f(old, new, out)),
    }
}
