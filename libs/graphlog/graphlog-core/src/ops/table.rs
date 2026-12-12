use crate::node::{Interner, Partition, Table};
use crate::types::{CtorId, Error, MergePolicy, RowId, TOMBSTONE, Type};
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
#[inline]
pub fn lookup(table: &Table, ctor: CtorId, keys: &[u32]) -> Result<Option<RowId>, Error> {
    let part = table.partition(ctor)?;
    if keys.len() != part.key_cols.len() {
        return Ok(None);
    }
    if part.dense_direct {
        let ku = keys[0] as usize;
        return Ok(part
            .dense_map
            .get(ku)
            .copied()
            .filter(|&r| r != TOMBSTONE)
            .map(RowId));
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

/// Batch point lookup in `table`'s `ctor` partition over columnar query slices `key_cols`.
///
/// Writes `Some(row)` or `None` into `out` for each query index `0..len`.
pub fn lookup_batch(
    table: &Table,
    ctor: CtorId,
    key_cols: &[&[u32]],
    out: &mut Vec<Option<RowId>>,
) -> Result<(), Error> {
    let part = table.partition(ctor)?;
    if key_cols.len() != part.key_cols.len() {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: part.key_cols.len(),
            got: key_cols.len(),
        });
    }
    let len = key_cols.first().map_or(0, |c| c.len());
    out.clear();
    out.resize(len, None);
    if len == 0 || part.is_empty() {
        return Ok(());
    }
    if part.dense_direct {
        let ks = key_cols[0];
        let dm = &part.dense_map;
        for (slot, &k) in out.iter_mut().zip(ks.iter()) {
            if let Some(&r) = dm.get(k as usize)
                && r != TOMBSTONE
            {
                *slot = Some(RowId(r));
            }
        }
        return Ok(());
    }

    let mut owned_cols: Vec<Vec<u32>> = Vec::new();
    let canon_slices: Vec<&[u32]> = if let Some((a, b)) = part.schema.commutative {
        let mut ca = key_cols[a].to_vec();
        let mut cb = key_cols[b].to_vec();
        for i in 0..len {
            if ca[i] > cb[i] {
                std::mem::swap(&mut ca[i], &mut cb[i]);
            }
        }
        owned_cols.push(ca);
        owned_cols.push(cb);
        let mut slices = key_cols.to_vec();
        slices[a] = &owned_cols[0];
        slices[b] = &owned_cols[1];
        slices
    } else {
        key_cols.to_vec()
    };

    let mut hashes = vec![0u32; len];
    tir_adt::simd::hash_rows(&canon_slices, &mut hashes);
    part.hash_index
        .find_batch_pipelined(&hashes, &canon_slices, &part.key_cols, out);
    Ok(())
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

/// Bulk-inserts flat row-major keys (`n_rows * n_keys`) into a `Prop` relation partition
/// (`out_type == None && payload_cols.is_empty()`), pre-reserving capacity once and avoiding
/// per-row dispatch, resize checks, and `RefCell` churn.
pub fn insert_prop_rows_flat(
    table: &mut Table,
    ctor: CtorId,
    flat_keys: &[u32],
) -> Result<bool, Error> {
    if flat_keys.is_empty() {
        return Ok(false);
    }
    let idx = ctor.0 as usize;
    let Some(part) = table.partitions.get_mut(idx) else {
        return Err(Error::UnknownCtor(ctor));
    };
    let n_keys = part.key_cols.len();
    if n_keys == 0 || !flat_keys.len().is_multiple_of(n_keys) {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: n_keys,
            got: flat_keys.len(),
        });
    }
    if part.schema.out_type.is_some()
        || !part.payload_cols.is_empty()
        || part.schema.commutative.is_some()
        || part.schema.key_types.contains(&Type::Node)
    {
        let mut any = false;
        for row in flat_keys.chunks_exact(n_keys) {
            let (_, _, changed) = insert_tracked(table, ctor, row, None, &[])?;
            any |= changed;
        }
        return Ok(any);
    }

    let n_rows = flat_keys.len() / n_keys;
    let ts = table.timestamp;
    let mut inserted = 0usize;

    if part.dense_direct {
        let mut max_key = 0u32;
        for &k in flat_keys {
            if k > max_key {
                max_key = k;
            }
        }
        if (max_key as usize) <= 4_194_304 {
            let need_map = max_key as usize + 1;
            if need_map > part.dense_map.len() {
                part.dense_map.resize(need_map, TOMBSTONE);
            }
            part.key_cols[0].reserve(n_rows);
            part.timestamp.reserve(n_rows);
            part.row_hashes.reserve(n_rows);
            part.row_ids.reserve(n_rows);
            part.live.reserve(n_rows);
            let mut row_num = part.live.len() as u32;
            for &k in flat_keys {
                let slot = &mut part.dense_map[k as usize];
                if *slot == TOMBSTONE {
                    *slot = row_num;
                    part.key_cols[0].push(k);
                    part.timestamp.push(ts);
                    part.row_hashes.push(0);
                    part.row_ids.push(row_num);
                    part.live.push(1);
                    row_num += 1;
                    inserted += 1;
                }
            }
            if inserted > 0 {
                part.live_count += inserted;
                part.max_timestamp = part.max_timestamp.max(ts);
                part.version = part.version.wrapping_add(1);
                if !table.refinements.is_empty() {
                    table.refinements.dirty = true;
                }
                return Ok(true);
            }
            return Ok(false);
        }
        part.fallback_to_hash_index();
    }

    part.reserve_additional(n_rows);
    inserted += match n_keys {
        2 => insert_prop_rows_fixed::<2>(part, flat_keys, ts),
        3 => insert_prop_rows_fixed::<3>(part, flat_keys, ts),
        _ => {
            let mut count = 0usize;
            let mut row_num = part.live.len() as u32;
            for keys in flat_keys.chunks_exact(n_keys) {
                let h = tir_adt::simd::hash_row(keys);
                if let Err(slot_idx) =
                    part.hash_index
                        .find_or_empty_slot_prealloc(h, keys, &part.key_cols)
                {
                    for (col, &k) in part.key_cols.iter_mut().zip(keys.iter()) {
                        col.push(k);
                    }
                    part.timestamp.push(ts);
                    part.row_hashes.push(h);
                    part.row_ids.push(row_num);
                    part.live.push(1);
                    part.hash_index
                        .put_at_empty_slot(slot_idx, h, RowId(row_num));
                    row_num += 1;
                    count += 1;
                }
            }
            count
        }
    };
    if inserted > 0 {
        part.live_count += inserted;
        part.max_timestamp = part.max_timestamp.max(ts);
        part.version = part.version.wrapping_add(1);
        if !table.refinements.is_empty() {
            table.refinements.dirty = true;
        }
        Ok(true)
    } else {
        Ok(false)
    }
}

#[inline(always)]
fn insert_prop_rows_fixed<const N: usize>(
    part: &mut Partition,
    flat_keys: &[u32],
    ts: u32,
) -> usize {
    let mut row_num = part.live.len() as u32;
    let mut inserted = 0usize;
    let (chunks, _) = flat_keys.as_chunks::<N>();
    for &keys in chunks {
        let h = tir_adt::simd::hash_row(&keys);
        let cols: [&[u32]; N] = std::array::from_fn(|c| part.key_cols[c].as_slice());
        if let Err(slot_idx) = part.hash_index.find_or_empty_slot_fixed(h, keys, cols) {
            for c in 0..N {
                part.key_cols[c].push(keys[c]);
            }
            part.timestamp.push(ts);
            part.row_hashes.push(h);
            part.row_ids.push(row_num);
            part.live.push(1);
            part.hash_index
                .put_at_empty_slot(slot_idx, h, RowId(row_num));
            row_num += 1;
            inserted += 1;
        }
    }
    inserted
}

#[inline(always)]
fn insert_batch_prop_fixed<const N: usize>(
    part: &mut Partition,
    canon_slices: &[&[u32]],
    hashes: &[u32],
    len: usize,
    ts: u32,
) -> bool {
    const PREFETCH_DIST: usize = 16;
    let mut any_changed = false;
    for i in 0..len {
        if i + PREFETCH_DIST < len {
            part.hash_index.prefetch_bucket(hashes[i + PREFETCH_DIST]);
        }
        let keys: [u32; N] = std::array::from_fn(|c| canon_slices[c][i]);
        let h = hashes[i];
        let cols: [&[u32]; N] = std::array::from_fn(|c| part.key_cols[c].as_slice());
        if let Err(slot_idx) = part.hash_index.find_or_empty_slot_fixed(h, keys, cols) {
            let row_num = part.live.len() as u32;
            for c in 0..N {
                part.key_cols[c].push(keys[c]);
            }
            part.live.push(1);
            part.row_hashes.push(h);
            part.row_ids.push(row_num);
            part.timestamp.push(ts);
            part.live_count += 1;
            part.hash_index.put_or_grow(
                slot_idx,
                h,
                RowId(row_num),
                (len - i).min(part.live_count.max(16)),
            );
            any_changed = true;
        }
    }
    any_changed
}

fn insert_batch_prop(
    part: &mut Partition,
    canon_slices: &[&[u32]],
    hashes: &[u32],
    kbuf: &mut [u32],
    len: usize,
    ts: u32,
) -> bool {
    const PREFETCH_DIST: usize = 16;
    let n_keys = part.key_cols.len();
    match n_keys {
        1 => insert_batch_prop_fixed::<1>(part, canon_slices, hashes, len, ts),
        2 => insert_batch_prop_fixed::<2>(part, canon_slices, hashes, len, ts),
        3 => insert_batch_prop_fixed::<3>(part, canon_slices, hashes, len, ts),
        _ => {
            let mut any_changed = false;
            for i in 0..len {
                if i + PREFETCH_DIST < len {
                    part.hash_index.prefetch_bucket(hashes[i + PREFETCH_DIST]);
                }
                for c in 0..n_keys {
                    kbuf[c] = canon_slices[c][i];
                }
                let h = hashes[i];
                if let Err(slot_idx) =
                    part.hash_index
                        .find_or_empty_slot_prealloc(h, kbuf, &part.key_cols)
                {
                    let row_num = part.live.len() as u32;
                    for (col, &k) in part.key_cols.iter_mut().zip(kbuf.iter()) {
                        col.push(k);
                    }
                    part.live.push(1);
                    part.row_hashes.push(h);
                    part.row_ids.push(row_num);
                    part.timestamp.push(ts);
                    part.live_count += 1;
                    part.hash_index.put_or_grow(
                        slot_idx,
                        h,
                        RowId(row_num),
                        (len - i).min(part.live_count.max(16)),
                    );
                    any_changed = true;
                }
            }
            any_changed
        }
    }
}

fn insert_batch_nat_minmax(
    part: &mut Partition,
    canon_slices: &[&[u32]],
    oc: &[u32],
    hashes: &[u32],
    len: usize,
    ts: u32,
) -> bool {
    const PREFETCH_DIST: usize = 16;
    let is_max = matches!(part.schema.merge, MergePolicy::Max);
    let s0 = canon_slices[0];
    let s1 = canon_slices[1];
    let mut any_changed = false;
    for i in 0..len {
        if i + PREFETCH_DIST < len {
            part.hash_index.prefetch_bucket(hashes[i + PREFETCH_DIST]);
        }
        let k0 = s0[i];
        let k1 = s1[i];
        let ov = oc[i];
        let h = hashes[i];
        let probe = part.hash_index.find_or_empty_slot_fixed(
            h,
            [k0, k1],
            [part.key_cols[0].as_slice(), part.key_cols[1].as_slice()],
        );
        match probe {
            Ok(existing) => {
                let r = existing.0 as usize;
                let cur = part.out_col[r];
                let next = if is_max { cur.max(ov) } else { cur.min(ov) };
                if next != cur {
                    part.replace_row_out(existing, &[k0, k1], Some(next), &[], h, ts);
                    any_changed = true;
                }
            }
            Err(slot_idx) => {
                let row_num = part.live.len() as u32;
                part.key_cols[0].push(k0);
                part.key_cols[1].push(k1);
                part.out_col.push(ov);
                part.live.push(1);
                part.row_hashes.push(h);
                part.row_ids.push(row_num);
                part.timestamp.push(ts);
                part.live_count += 1;
                part.hash_index.put_or_grow(
                    slot_idx,
                    h,
                    RowId(row_num),
                    (len - i).min(part.live_count.max(16)),
                );
                any_changed = true;
            }
        }
    }
    if any_changed {
        part.maybe_compact();
    }
    any_changed
}

/// Removes the live row matching `keys` from `table`'s `ctor` partition, if present.
pub fn remove(table: &mut Table, ctor: CtorId, keys: &[u32]) -> Result<bool, Error> {
    let idx = ctor.0 as usize;
    let Some(part) = table.partitions.get_mut(idx) else {
        return Err(Error::UnknownCtor(ctor));
    };
    if keys.len() != part.key_cols.len() {
        return Ok(false);
    }
    let row = if part.dense_direct {
        let ku = keys[0] as usize;
        match part.dense_map.get(ku).copied() {
            Some(r) if r != TOMBSTONE => RowId(r),
            _ => return Ok(false),
        }
    } else {
        let mut kbuf = [0u32; 8];
        let mut kheap = Vec::new();
        let probe_keys: &[u32] = if let Some((a, b)) = part.schema.commutative
            && keys[a] > keys[b]
        {
            if keys.len() <= 8 {
                kbuf[..keys.len()].copy_from_slice(keys);
                kbuf.swap(a, b);
                &kbuf[..keys.len()]
            } else {
                kheap.extend_from_slice(keys);
                kheap.swap(a, b);
                &kheap
            }
        } else {
            keys
        };
        let hash = tir_adt::simd::hash_row(probe_keys);
        let Some(row) = part.hash_index.find(hash, probe_keys, &part.key_cols) else {
            return Ok(false);
        };
        row
    };
    part.kill_row(row);
    part.maybe_compact();
    Ok(true)
}

/// Vectorized batch removal of rows matching `key_cols` from `table`'s `ctor` partition.
/// Returns `true` if at least one live row was removed.
pub fn remove_batch(
    table: &mut Table,
    ctor: CtorId,
    key_cols: &[&[u32]],
    len: usize,
) -> Result<bool, Error> {
    if len == 0 {
        return Ok(false);
    }
    let idx = ctor.0 as usize;
    let Some(part) = table.partitions.get_mut(idx) else {
        return Err(Error::UnknownCtor(ctor));
    };
    let n_keys = part.key_cols.len();
    if key_cols.len() != n_keys {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: n_keys,
            got: key_cols.len(),
        });
    }
    if part.is_empty() {
        return Ok(false);
    }
    if part.dense_direct && n_keys == 1 {
        let mut any = false;
        for &k in &key_cols[0][..len] {
            let ku = k as usize;
            if let Some(&r) = part.dense_map.get(ku)
                && r != TOMBSTONE
            {
                part.kill_row(RowId(r));
                any = true;
            }
        }
        if any {
            part.maybe_compact();
        }
        return Ok(any);
    }
    let mut kbuf = [0u32; 8];
    let mut kheap = Vec::new();
    let keys: &mut [u32] = if n_keys <= 8 {
        &mut kbuf[..n_keys]
    } else {
        kheap.resize(n_keys, 0);
        &mut kheap
    };
    let comm = part.schema.commutative;
    let mut any = false;
    #[allow(clippy::needless_range_loop)]
    for i in 0..len {
        for (c, key) in keys.iter_mut().enumerate() {
            *key = key_cols[c][i];
        }
        if let Some((a, b)) = comm
            && keys[a] > keys[b]
        {
            keys.swap(a, b);
        }
        let hash = tir_adt::simd::hash_row(keys);
        if let Some(row) = part.hash_index.find(hash, keys, &part.key_cols) {
            part.kill_row(row);
            any = true;
        }
    }
    if any {
        part.maybe_compact();
    }
    Ok(any)
}

/// Updates payload column `col` in place on the live row matching `keys`, if present.
pub fn set_payload_col(
    table: &mut Table,
    ctor: CtorId,
    keys: &[u32],
    col: usize,
    value: u32,
) -> Result<bool, Error> {
    let idx = ctor.0 as usize;
    let Some(part) = table.partitions.get_mut(idx) else {
        return Err(Error::UnknownCtor(ctor));
    };
    if keys.len() != part.key_cols.len() || col >= part.payload_cols.len() {
        return Ok(false);
    }
    let row = if part.dense_direct {
        let ku = keys[0] as usize;
        match part.dense_map.get(ku).copied() {
            Some(r) if r != TOMBSTONE => RowId(r),
            _ => return Ok(false),
        }
    } else {
        let mut kbuf = [0u32; 8];
        let mut kheap = Vec::new();
        let probe_keys: &[u32] = if let Some((a, b)) = part.schema.commutative
            && keys[a] > keys[b]
        {
            if keys.len() <= 8 {
                kbuf[..keys.len()].copy_from_slice(keys);
                kbuf.swap(a, b);
                &kbuf[..keys.len()]
            } else {
                kheap.extend_from_slice(keys);
                kheap.swap(a, b);
                &kheap
            }
        } else {
            keys
        };
        let hash = tir_adt::simd::hash_row(probe_keys);
        let Some(row) = part.hash_index.find(hash, probe_keys, &part.key_cols) else {
            return Ok(false);
        };
        row
    };
    let r = row.0 as usize;
    if part.payload_cols[col][r] != value {
        part.payload_cols[col][r] = value;
        part.version = part.version.wrapping_add(1);
    }
    Ok(true)
}

/// Single-probe lookup-or-insert for a `Nat`-output function partition (e.g. hash-consed IR exprs).
/// Returns `(output_id, inserted)`.
pub fn intern_nat_with(
    table: &mut Table,
    ctor: CtorId,
    keys: &[u32],
    alloc_out: impl FnOnce() -> u32,
) -> Result<(u32, bool), Error> {
    let idx = ctor.0 as usize;
    if idx >= table.partitions.len() {
        return Err(Error::UnknownCtor(ctor));
    }
    let ts = table.timestamp;
    let part = &mut table.partitions[idx];
    let n_keys = part.key_cols.len();
    if keys.len() != n_keys {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: n_keys,
            got: keys.len(),
        });
    }
    if !part.payload_cols.is_empty() {
        return Err(Error::PayloadArityMismatch {
            ctor: part.schema.name.clone(),
            expected: part.payload_cols.len(),
            got: 0,
        });
    }
    if part.dense_direct && n_keys == 1 {
        let k = keys[0];
        let ku = k as usize;
        if let Some(&existing) = part.dense_map.get(ku)
            && existing != TOMBSTONE
        {
            return Ok((part.out_col[existing as usize], false));
        }
        if ku <= 1_048_576 && ku <= (part.live_count + 2).saturating_mul(8).max(65536) {
            let out_id = alloc_out();
            let _ = part.push_dense_row(k, Some(out_id), &[], ts);
            if !table.refinements.is_empty() {
                table.refinements.dirty = true;
            }
            return Ok((out_id, true));
        }
        part.fallback_to_hash_index();
    }
    let mut kbuf = [0u32; 8];
    let mut kheap = Vec::new();
    let probe_keys: &[u32] = if let Some((a, b)) = part.schema.commutative
        && keys[a] > keys[b]
    {
        if n_keys <= 8 {
            kbuf[..n_keys].copy_from_slice(keys);
            kbuf.swap(a, b);
            &kbuf[..n_keys]
        } else {
            kheap.extend_from_slice(keys);
            kheap.swap(a, b);
            &kheap
        }
    } else {
        keys
    };
    let h = tir_adt::simd::hash_row(probe_keys);
    match part
        .hash_index
        .find_or_empty_slot(h, probe_keys, &part.key_cols)
    {
        Ok(row) => Ok((part.out_col[row.0 as usize], false)),
        Err(slot_idx) => {
            let out_id = alloc_out();
            part.push_row_at_slot(probe_keys, Some(out_id), &[], h, slot_idx, ts);
            if !table.refinements.is_empty() {
                table.refinements.dirty = true;
            }
            Ok((out_id, true))
        }
    }
}

#[inline]
fn alloc_seq_id(seqs: &mut Vec<u32>, seq: u16) -> u32 {
    let idx = seq as usize;
    if idx >= seqs.len() {
        seqs.resize(idx + 1, 0);
    }
    let id = seqs[idx];
    seqs[idx] = id + 1;
    id
}

#[inline]
fn resolve_fresh_out(
    part: &Partition,
    uf: &mut UnionFind,
    seqs: &mut Vec<u32>,
    in_out: Option<u32>,
) -> Option<u32> {
    match (part.schema.out_type, in_out) {
        (Some(_), Some(v)) => Some(v),
        (Some(Type::Node), None) => Some(uf.make_set()),
        (Some(Type::Nat), None) if part.schema.alloc_seq.is_some() => {
            Some(alloc_seq_id(seqs, part.schema.alloc_seq.unwrap()))
        }
        (Some(_), None) => Some(0),
        (None, _) => None,
    }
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
    let ints = &mut table.ints;
    let seqs = &mut table.seqs;
    let res = insert_into_partition(part, uf, ints, seqs, keys, out, payload, ts)?;
    if res.2 && !table.refinements.is_empty() {
        table.refinements.dirty = true;
    }
    Ok(res)
}

#[allow(clippy::too_many_arguments)]
fn insert_batch_dense_direct(
    part: &mut Partition,
    uf: &mut UnionFind,
    ints: &mut Interner<i64>,
    seqs: &mut Vec<u32>,
    ks: &[u32],
    out_col: Option<&[u32]>,
    payload_cols: &[&[u32]],
    len: usize,
    ts: u32,
    mut out_bound: Option<&mut Vec<u32>>,
) -> Result<bool, Error> {
    let n_pay = part.payload_cols.len();
    if let Some(ref mut ob) = out_bound {
        ob.clear();
        ob.reserve(len);
    }
    let max_k = ks[..len].iter().copied().max().unwrap_or(0) as usize;
    if max_k >= part.dense_map.len() {
        part.dense_map.resize(max_k + 1, TOMBSTONE);
    }
    if part.schema.out_type.is_none() && n_pay == 0 && out_bound.is_none() {
        part.key_cols[0].reserve(len);
        part.live.reserve(len);
        part.row_hashes.reserve(len);
        part.row_ids.reserve(len);
        part.timestamp.reserve(len);
        let mut any_changed = false;
        for &k in &ks[..len] {
            let ku = k as usize;
            if part.dense_map[ku] != TOMBSTONE {
                continue;
            }
            let row_num = part.live.len() as u32;
            part.key_cols[0].push(k);
            part.live.push(1);
            part.row_hashes.push(0);
            part.row_ids.push(row_num);
            part.timestamp.push(ts);
            part.live_count += 1;
            part.dense_map[ku] = row_num;
            any_changed = true;
        }
        if any_changed {
            part.max_timestamp = part.max_timestamp.max(ts);
            part.version = part.version.wrapping_add(1);
        }
        return Ok(any_changed);
    }
    let mut pay_buf = [0u32; 8];
    let mut pay_heap = Vec::new();
    let pbuf: &mut [u32] = if n_pay <= 8 {
        &mut pay_buf[..n_pay]
    } else {
        pay_heap.resize(n_pay, 0);
        &mut pay_heap
    };
    let mut any_changed = false;
    for i in 0..len {
        let k = ks[i];
        let in_out = out_col.map(|c| c[i]);
        for c in 0..n_pay {
            pbuf[c] = payload_cols[c][i];
        }
        let ku = k as usize;
        let (out_val, changed) = if let Some(&existing) = part.dense_map.get(ku)
            && existing != TOMBSTONE
        {
            let (_, ov, ch) =
                merge_into_existing(part, uf, ints, RowId(existing), in_out, pbuf, 0, ts)?;
            (ov, ch)
        } else {
            let out_opt = resolve_fresh_out(part, uf, seqs, in_out);
            let _ = part.push_dense_row(k, out_opt, pbuf, ts);
            (out_opt.unwrap_or(0), true)
        };
        any_changed |= changed;
        if let Some(ref mut ob) = out_bound {
            ob.push(out_val);
        }
    }
    Ok(any_changed)
}

fn batch_buffer<'a>(stack: &'a mut [u32], heap: &'a mut Vec<u32>, len: usize) -> &'a mut [u32] {
    if len <= stack.len() {
        &mut stack[..len]
    } else {
        heap.resize(len, 0);
        heap
    }
}

// Vectorized batch insertion: SIMD-hashes all `len` key rows, prefetches hash buckets,
// and single-probe inserts or merges into `ctor`. Writes resulting output IDs into `out_bound`.
pub(crate) fn insert_batch(
    table: &mut Table,
    ctor: CtorId,
    key_cols: &[&[u32]],
    out_col: Option<&[u32]>,
    payload_cols: &[&[u32]],
    len: usize,
    mut out_bound: Option<&mut Vec<u32>>,
) -> Result<bool, Error> {
    if len == 0 {
        if let Some(ob) = out_bound {
            ob.clear();
        }
        return Ok(false);
    }
    let idx = ctor.0 as usize;
    if idx >= table.partitions.len() {
        return Err(Error::UnknownCtor(ctor));
    }
    let ts = table.timestamp;
    let part = &mut table.partitions[idx];
    let uf = &mut table.uf;
    let ints = &mut table.ints;
    let seqs = &mut table.seqs;
    let n_keys = part.key_cols.len();
    let n_pay = part.payload_cols.len();
    if key_cols.len() != n_keys {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: n_keys,
            got: key_cols.len(),
        });
    }
    if payload_cols.len() != n_pay {
        return Err(Error::PayloadArityMismatch {
            ctor: part.schema.name.clone(),
            expected: n_pay,
            got: payload_cols.len(),
        });
    }

    if part.dense_direct && n_keys == 1 {
        let ks = key_cols[0];
        let max_k = ks[..len].iter().copied().max().unwrap_or(0) as usize;
        if max_k <= 1_048_576 && max_k <= (part.live_count + len + 1).saturating_mul(8).max(65536) {
            let any_changed = insert_batch_dense_direct(
                part,
                uf,
                ints,
                seqs,
                ks,
                out_col,
                payload_cols,
                len,
                ts,
                out_bound,
            )?;
            if any_changed && !table.refinements.is_empty() {
                table.refinements.dirty = true;
            }
            return Ok(any_changed);
        }
    }
    part.fallback_to_hash_index();

    let mut owned_comm: Vec<Vec<u32>> = Vec::new();
    let mut comm_slices_vec: Vec<&[u32]> = Vec::new();
    let canon_slices: &[&[u32]] = if let Some((a, b)) = part.schema.commutative {
        let mut ca = key_cols[a].to_vec();
        let mut cb = key_cols[b].to_vec();
        for i in 0..len {
            if ca[i] > cb[i] {
                std::mem::swap(&mut ca[i], &mut cb[i]);
            }
        }
        owned_comm.push(ca);
        owned_comm.push(cb);
        comm_slices_vec.extend_from_slice(key_cols);
        comm_slices_vec[a] = &owned_comm[0];
        comm_slices_vec[b] = &owned_comm[1];
        &comm_slices_vec
    } else {
        key_cols
    };

    let mut hashes_stack = [0u32; 64];
    let mut hashes_heap = Vec::new();
    let hashes = batch_buffer(&mut hashes_stack, &mut hashes_heap, len);
    if n_keys > 0 {
        tir_adt::simd::hash_rows(canon_slices, hashes);
    } else {
        hashes.fill(tir_adt::simd::hash_row(&[]));
    }

    if !part.hash_index.has_room_for_one() {
        part.hash_index
            .ensure_capacity(part.live_count + len.min(part.live_count.max(16)));
    }
    if let Some(ref mut ob) = out_bound {
        ob.clear();
        ob.reserve(len);
    }

    let mut key_buf = [0u32; 8];
    let mut key_heap = Vec::new();
    let kbuf = batch_buffer(&mut key_buf, &mut key_heap, n_keys);

    const PREFETCH_DIST: usize = 16;
    if part.schema.out_type.is_none() && n_pay == 0 && out_bound.is_none() {
        let any_changed = insert_batch_prop(part, canon_slices, hashes, kbuf, len, ts);
        if any_changed {
            part.max_timestamp = part.max_timestamp.max(ts);
            part.version = part.version.wrapping_add(1);
            if !table.refinements.is_empty() {
                table.refinements.dirty = true;
            }
        }
        return Ok(any_changed);
    }

    // Fast path for 2-key `Nat` Min/Max functions (e.g. `def_pt`, `last_use_pt`, `backedge_max_tail`).
    if n_keys == 2
        && n_pay == 0
        && out_bound.is_none()
        && part.schema.out_type == Some(Type::Nat)
        && matches!(part.schema.merge, MergePolicy::Min | MergePolicy::Max)
        && let Some(oc) = out_col
    {
        let any_changed = insert_batch_nat_minmax(part, canon_slices, oc, hashes, len, ts);
        if any_changed {
            part.max_timestamp = part.max_timestamp.max(ts);
            part.version = part.version.wrapping_add(1);
            if !table.refinements.is_empty() {
                table.refinements.dirty = true;
            }
        }
        return Ok(any_changed);
    }

    let mut pay_buf = [0u32; 8];
    let mut pay_heap = Vec::new();
    let pbuf = batch_buffer(&mut pay_buf, &mut pay_heap, n_pay);

    let mut any_changed = false;
    for i in 0..len {
        if i + PREFETCH_DIST < len {
            part.hash_index.prefetch_bucket(hashes[i + PREFETCH_DIST]);
        }
        for c in 0..n_keys {
            kbuf[c] = canon_slices[c][i];
        }
        for c in 0..n_pay {
            pbuf[c] = payload_cols[c][i];
        }
        let in_out = out_col.map(|oc| oc[i]);
        let h = hashes[i];
        let val = match part
            .hash_index
            .find_or_empty_slot_prealloc(h, kbuf, &part.key_cols)
        {
            Ok(existing) => {
                let (_, out_val, changed) =
                    merge_into_existing(part, uf, ints, existing, in_out, pbuf, h, ts)?;
                any_changed |= changed;
                out_val
            }
            Err(slot_idx) => {
                let out_opt = resolve_fresh_out(part, uf, seqs, in_out);
                let row_num = part.live.len() as u32;
                let row_id = RowId(row_num);
                for (col, &k) in part.key_cols.iter_mut().zip(kbuf.iter()) {
                    col.push(k);
                }
                if let Some(v) = out_opt {
                    part.out_col.push(v);
                }
                for (col, &p) in part.payload_cols.iter_mut().zip(pbuf.iter()) {
                    col.push(p);
                }
                part.timestamp.push(ts);
                part.row_hashes.push(h);
                part.row_ids.push(row_num);
                part.live.push(1);
                part.live_count += 1;
                part.hash_index.put_or_grow(
                    slot_idx,
                    h,
                    row_id,
                    (len - i).min(part.live_count.max(16)),
                );
                part.max_timestamp = part.max_timestamp.max(ts);
                part.version = part.version.wrapping_add(1);
                any_changed = true;
                out_opt.unwrap_or(0)
            }
        };
        if let Some(ref mut ob) = out_bound {
            ob.push(val);
        }
    }

    if any_changed && !table.refinements.is_empty() {
        table.refinements.dirty = true;
    }
    Ok(any_changed)
}

#[derive(Default)]
struct RebuildScratch {
    moved_col: Vec<u32>,
    moved_rows: Vec<u32>,
    delta_keys: Vec<Vec<u32>>,
    delta_out: Vec<u32>,
    delta_payload: Vec<Vec<u32>>,
    delta_hashes: Vec<u32>,
}

/// Restores congruence closure and refinement closure across `table`'s union-find,
/// refinement graph, node containers, and partitions.
///
/// Repeats until no new IDs are displaced and no refinement SCC or monotonicity edge
/// is discovered. Returns `true` if any canonicalization, union, or refinement occurred.
pub fn rebuild(table: &mut Table) -> Result<bool, Error> {
    if !table.uf.is_dirty() && !table.refinements.dirty {
        return Ok(false);
    }
    let mut any_work = false;
    let mut scratch = RebuildScratch::default();

    loop {
        let uf_changed = table.uf.flatten_fast();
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
                rebuild_partition(
                    part,
                    &mut table.uf,
                    &mut table.ints,
                    list_map,
                    opt_map,
                    ts,
                    &mut scratch,
                )?;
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

#[allow(clippy::too_many_arguments)]
fn insert_into_partition(
    part: &mut Partition,
    uf: &mut UnionFind,
    ints: &mut Interner<i64>,
    seqs: &mut Vec<u32>,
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

    if part.dense_direct {
        let k = keys[0];
        let ku = k as usize;
        if let Some(&existing) = part.dense_map.get(ku)
            && existing != TOMBSTONE
        {
            return merge_into_existing(part, uf, ints, RowId(existing), out, payload, 0, ts);
        }
        if ku <= 1_048_576 && ku <= (part.live_count + 1).saturating_mul(8).max(65536) {
            let out_opt = resolve_fresh_out(part, uf, seqs, out);
            let row_id = part.push_dense_row(k, out_opt, payload, ts);
            return Ok((row_id, out_opt.unwrap_or(0), true));
        }
        part.fallback_to_hash_index();
    }

    // Canonicalize commutative key pair on insert (`key[a] <= key[b]`).
    let mut swapped_stack = [0u32; 8];
    let mut swapped_heap = Vec::new();
    let canon_keys: &[u32] = if let Some((a, b)) = part.schema.commutative
        && keys[a] > keys[b]
    {
        if keys.len() <= 8 {
            swapped_stack[..keys.len()].copy_from_slice(keys);
            swapped_stack.swap(a, b);
            &swapped_stack[..keys.len()]
        } else {
            swapped_heap.extend_from_slice(keys);
            swapped_heap.swap(a, b);
            &swapped_heap
        }
    } else {
        keys
    };

    let hash = tir_adt::simd::hash_row(canon_keys);
    match part
        .hash_index
        .find_or_empty_slot(hash, canon_keys, &part.key_cols)
    {
        Ok(existing) => merge_into_existing(part, uf, ints, existing, out, payload, hash, ts),
        Err(slot_idx) => {
            let out_opt = resolve_fresh_out(part, uf, seqs, out);
            let row_id = part.push_row_at_slot(canon_keys, out_opt, payload, hash, slot_idx, ts);
            Ok((row_id, out_opt.unwrap_or(0), true))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn merge_into_existing(
    part: &mut Partition,
    uf: &mut UnionFind,
    ints: &mut Interner<i64>,
    row: RowId,
    incoming_out: Option<u32>,
    incoming_payload: &[u32],
    hash: u32,
    ts: u32,
) -> Result<(RowId, u32, bool), Error> {
    let r = row.0 as usize;
    let mut out_changed = false;
    let mut uf_merged = false;
    let mut final_out = part.output(row);

    if let (Some(out_ty), Some(new_out)) = (part.schema.out_type, incoming_out) {
        let old_out = part.out_col[r];
        if out_ty.is_eq() {
            if old_out != new_out {
                let ra = uf.find(old_out);
                let rb = uf.find(new_out);
                if ra != rb {
                    let root = uf.union(ra, rb);
                    uf_merged = true;
                    if root != old_out {
                        final_out = Some(root);
                        out_changed = true;
                    }
                } else if ra != old_out {
                    final_out = Some(ra);
                    out_changed = true;
                }
            }
        } else {
            let mut merged = [old_out];
            if apply_merge(
                &part.schema.merge,
                &part.schema.name,
                &[out_ty],
                ints,
                &[old_out],
                &[new_out],
                &mut merged,
            )? {
                final_out = Some(merged[0]);
                out_changed = true;
            }
        }
    }

    let n_pay = part.payload_cols.len();
    let mut payload_changed = false;
    let mut old_stack = [0u32; 8];
    let mut merged_stack = [0u32; 8];
    let mut old_heap = Vec::new();
    let mut merged_heap = Vec::new();
    let merged_payload: &[u32] = if n_pay == 0 {
        &[]
    } else if n_pay <= 8 {
        for (c, col) in part.payload_cols.iter().enumerate() {
            let v = col[r];
            old_stack[c] = v;
            merged_stack[c] = v;
        }
        if apply_merge(
            &part.schema.merge,
            &part.schema.name,
            &part.schema.payload_types,
            ints,
            &old_stack[..n_pay],
            incoming_payload,
            &mut merged_stack[..n_pay],
        )? {
            payload_changed = true;
        }
        &merged_stack[..n_pay]
    } else {
        old_heap.extend(part.payload_cols.iter().map(|c| c[r]));
        merged_heap.extend_from_slice(&old_heap);
        if apply_merge(
            &part.schema.merge,
            &part.schema.name,
            &part.schema.payload_types,
            ints,
            &old_heap,
            incoming_payload,
            &mut merged_heap,
        )? {
            payload_changed = true;
        }
        &merged_heap
    };

    if out_changed {
        // Joinable `out_col` changed: kill old row and re-append at tail so `DenseTrie::merge`
        // and monotonic `timestamp` stay valid.
        if part.dense_direct {
            let k = part.key_cols[0][r];
            let mut new_row = part.replace_row_out(row, &[k], final_out, merged_payload, 0, ts);
            if part.maybe_compact() {
                new_row = RowId((part.live_count - 1) as u32);
            }
            return Ok((new_row, final_out.unwrap_or(0), true));
        }
        let n_keys = part.key_cols.len();
        let mut key_stack = [0u32; 8];
        let mut key_heap = Vec::new();
        let keys: &[u32] = if n_keys <= 8 {
            for (c, col) in part.key_cols.iter().enumerate() {
                key_stack[c] = col[r];
            }
            &key_stack[..n_keys]
        } else {
            key_heap.extend(part.key_cols.iter().map(|c| c[r]));
            &key_heap
        };
        let h = if hash == 0 {
            tir_adt::simd::hash_row(keys)
        } else {
            hash
        };
        let mut new_row = part.replace_row_out(row, keys, final_out, merged_payload, h, ts);
        if part.maybe_compact() {
            new_row = RowId((part.live_count - 1) as u32);
        }
        return Ok((new_row, final_out.unwrap_or(0), true));
    }

    if payload_changed {
        for (col, &v) in part.payload_cols.iter_mut().zip(merged_payload.iter()) {
            col[r] = v;
        }
        part.version = part.version.wrapping_add(1);
    }
    Ok((row, final_out.unwrap_or(0), payload_changed || uf_merged))
}

fn rebuild_partition(
    part: &mut Partition,
    uf: &mut UnionFind,
    ints: &mut Interner<i64>,
    list_map: Option<&[u32]>,
    opt_map: Option<&[u32]>,
    ts: u32,
    scratch: &mut RebuildScratch,
) -> Result<bool, Error> {
    if part.live_count == 0 {
        return Ok(false);
    }

    // Non-indexed payload columns can be canonicalized in place.
    for (col_idx, &ty) in part.schema.payload_types.iter().enumerate() {
        match ty {
            Type::Node => {
                uf.canonicalize_column(&mut part.payload_cols[col_idx], &part.live);
            }
            Type::NodeList => {
                if let Some(m) = list_map {
                    canonicalize_slice(
                        &mut part.payload_cols[col_idx],
                        &part.live,
                        m,
                        &mut scratch.moved_col,
                    );
                }
            }
            Type::NodeOption => {
                if let Some(m) = opt_map {
                    canonicalize_slice(
                        &mut part.payload_cols[col_idx],
                        &part.live,
                        m,
                        &mut scratch.moved_col,
                    );
                }
            }
            _ => {}
        }
    }

    // Single-pass scan over joinable columns (`key_cols` + `out_col`) that detects moved rows
    // and directly populates canonicalized delta buffers without `vpgatherdd` or a second pass.
    let raw_len = part.live.len();
    let n_keys = part.key_cols.len();
    let n_payload = part.payload_cols.len();
    let has_out = part.schema.out_type.is_some();
    if !scan_moved_rows(part, uf.flat(), list_map, opt_map, scratch) {
        part.maybe_compact();
        return Ok(false);
    }
    part.fallback_to_hash_index();

    let n_moved = scratch.moved_rows.len();

    while scratch.delta_payload.len() < n_payload {
        scratch.delta_payload.push(Vec::new());
    }
    for c in 0..n_payload {
        let col = &part.payload_cols[c];
        let dst = &mut scratch.delta_payload[c];
        dst.clear();
        dst.reserve(n_moved);
        for &r in &scratch.moved_rows {
            dst.push(col[r as usize]);
        }
    }

    scratch.delta_hashes.clear();
    scratch.delta_hashes.resize(n_moved, 0);
    if n_keys > 0 {
        let mut slice_stack = [[].as_slice(); 8];
        let mut slice_heap = Vec::new();
        let slices: &[&[u32]] = if n_keys <= 8 {
            for c in 0..n_keys {
                slice_stack[c] = scratch.delta_keys[c].as_slice();
            }
            &slice_stack[..n_keys]
        } else {
            slice_heap.extend((0..n_keys).map(|c| scratch.delta_keys[c].as_slice()));
            &slice_heap
        };
        tir_adt::simd::hash_rows(slices, &mut scratch.delta_hashes);
    } else {
        scratch.delta_hashes.fill(tir_adt::simd::hash_row(&[]));
    }

    const PREFETCH_DIST: usize = 16;
    // Bulk rebuild: compact surviving unmoved rows and rebuild the hash index once instead of
    // paying `n_moved` random `kill_row` removals followed by a separate `maybe_compact` rehash.
    let bulk = n_moved >= 32
        && (raw_len + n_moved >= part.live_count * 2 || n_moved * 4 >= part.live_count);
    if bulk {
        part.compact_for_rebuild(&scratch.moved_rows, n_moved);
    } else {
        for i in 0..n_moved {
            if i + PREFETCH_DIST < n_moved {
                let r_ahead = scratch.moved_rows[i + PREFETCH_DIST] as usize;
                part.hash_index.prefetch_bucket(part.row_hashes[r_ahead]);
            }
            part.kill_row(RowId(scratch.moved_rows[i]));
        }
        part.reserve_additional(n_moved);
    }

    let mut key_buf = [0u32; 8];
    let mut key_heap = Vec::new();
    let kbuf: &mut [u32] = if n_keys <= 8 {
        &mut key_buf[..n_keys]
    } else {
        key_heap.resize(n_keys, 0);
        &mut key_heap
    };
    let mut pay_buf = [0u32; 8];
    let mut pay_heap = Vec::new();
    let pbuf: &mut [u32] = if n_payload <= 8 {
        &mut pay_buf[..n_payload]
    } else {
        pay_heap.resize(n_payload, 0);
        &mut pay_heap
    };

    for m in 0..n_moved {
        if m + PREFETCH_DIST < n_moved {
            part.hash_index
                .prefetch_bucket(scratch.delta_hashes[m + PREFETCH_DIST]);
        }
        for c in 0..n_keys {
            kbuf[c] = scratch.delta_keys[c][m];
        }
        for c in 0..n_payload {
            pbuf[c] = scratch.delta_payload[c][m];
        }
        let out_opt = has_out.then(|| scratch.delta_out[m]);
        let hash = scratch.delta_hashes[m];
        match part
            .hash_index
            .find_or_empty_slot(hash, kbuf, &part.key_cols)
        {
            Ok(existing) => {
                let _ = merge_into_existing(part, uf, ints, existing, out_opt, pbuf, hash, ts)?;
            }
            Err(slot_idx) => {
                part.push_row_at_slot(kbuf, out_opt, pbuf, hash, slot_idx, ts);
            }
        }
    }

    if !bulk {
        part.maybe_compact();
    }
    Ok(true)
}

fn scan_moved_rows(
    part: &Partition,
    uf_flat: &[u32],
    list_map: Option<&[u32]>,
    opt_map: Option<&[u32]>,
    scratch: &mut RebuildScratch,
) -> bool {
    let raw_len = part.live.len();
    let n_keys = part.key_cols.len();
    let has_out = part.schema.out_type.is_some();

    scratch.moved_rows.clear();
    while scratch.delta_keys.len() < n_keys {
        scratch.delta_keys.push(Vec::new());
    }
    for dk in scratch.delta_keys.iter_mut().take(n_keys) {
        dk.clear();
    }
    scratch.delta_out.clear();

    let only_uf = list_map.is_none() && opt_map.is_none();
    if only_uf
        && n_keys == 2
        && part.schema.key_types[0] == Type::Node
        && part.schema.key_types[1] == Type::Node
        && part.schema.out_type == Some(Type::Node)
    {
        let kc0 = part.key_cols[0].as_slice();
        let kc1 = part.key_cols[1].as_slice();
        let oc = part.out_col.as_slice();
        let comm = part.schema.commutative == Some((0, 1));
        let (left, right) = scratch.delta_keys.split_at_mut(1);
        let dk0 = &mut left[0];
        let dk1 = &mut right[0];
        let dout = &mut scratch.delta_out;
        let mrows = &mut scratch.moved_rows;
        let live = part.live.as_slice();
        for r in 0..raw_len {
            if live[r] == 0 {
                continue;
            }
            let k0 = kc0[r];
            let k1 = kc1[r];
            let o = oc[r];
            let fk0 = map_cell(uf_flat, k0);
            let fk1 = map_cell(uf_flat, k1);
            let fo = map_cell(uf_flat, o);
            if ((fk0 ^ k0) | (fk1 ^ k1) | (fo ^ o)) != 0 {
                mrows.push(r as u32);
                if comm && fk0 > fk1 {
                    dk0.push(fk1);
                    dk1.push(fk0);
                } else {
                    dk0.push(fk0);
                    dk1.push(fk1);
                }
                dout.push(fo);
            }
        }
        return !scratch.moved_rows.is_empty();
    }

    if only_uf
        && n_keys == 1
        && part.schema.key_types[0] == Type::Node
        && part.schema.out_type == Some(Type::Node)
    {
        let kc0 = part.key_cols[0].as_slice();
        let oc = part.out_col.as_slice();
        let dk0 = &mut scratch.delta_keys[0];
        let dout = &mut scratch.delta_out;
        let mrows = &mut scratch.moved_rows;
        let live = part.live.as_slice();
        for r in 0..raw_len {
            if live[r] == 0 {
                continue;
            }
            let k0 = kc0[r];
            let o = oc[r];
            let fk0 = map_cell(uf_flat, k0);
            let fo = map_cell(uf_flat, o);
            if ((fk0 ^ k0) | (fo ^ o)) != 0 {
                mrows.push(r as u32);
                dk0.push(fk0);
                dout.push(fo);
            }
        }
        return !scratch.moved_rows.is_empty();
    }

    if only_uf
        && n_keys == 1
        && part.schema.key_types[0] != Type::Node
        && part.schema.out_type == Some(Type::Node)
    {
        let kc0 = part.key_cols[0].as_slice();
        let oc = part.out_col.as_slice();
        let dk0 = &mut scratch.delta_keys[0];
        let dout = &mut scratch.delta_out;
        let mrows = &mut scratch.moved_rows;
        let live = part.live.as_slice();
        for r in 0..raw_len {
            if live[r] == 0 {
                continue;
            }
            let o = oc[r];
            let fo = map_cell(uf_flat, o);
            if fo != o {
                mrows.push(r as u32);
                dk0.push(kc0[r]);
                dout.push(fo);
            }
        }
        return !scratch.moved_rows.is_empty();
    }

    scan_moved_rows_generic(part, uf_flat, list_map, opt_map, has_out, scratch)
}

fn scan_moved_rows_generic(
    part: &Partition,
    uf_flat: &[u32],
    list_map: Option<&[u32]>,
    opt_map: Option<&[u32]>,
    has_out: bool,
    scratch: &mut RebuildScratch,
) -> bool {
    let raw_len = part.live.len();
    let n_keys = part.key_cols.len();
    let mut key_maps: [Option<&[u32]>; 8] = [None; 8];
    let mut key_maps_heap = Vec::new();
    let kmaps: &[Option<&[u32]>] = if n_keys <= 8 {
        for c in 0..n_keys {
            key_maps[c] = col_remap(part.schema.key_types[c], uf_flat, list_map, opt_map);
        }
        &key_maps[..n_keys]
    } else {
        key_maps_heap.extend(
            part.schema
                .key_types
                .iter()
                .map(|&ty| col_remap(ty, uf_flat, list_map, opt_map)),
        );
        &key_maps_heap
    };
    let out_map = part
        .schema
        .out_type
        .and_then(|ty| col_remap(ty, uf_flat, list_map, opt_map));

    if kmaps.iter().all(Option::is_none) && out_map.is_none() {
        return false;
    }

    let live = part.live.as_slice();
    for r in 0..raw_len {
        if live[r] == 0 {
            continue;
        }
        let mut moved = false;
        for c in 0..n_keys {
            if let Some(m) = kmaps[c] {
                let cell = part.key_cols[c][r];
                if map_cell(m, cell) != cell {
                    moved = true;
                    break;
                }
            }
        }
        if !moved && let Some(m) = out_map {
            let cell = part.out_col[r];
            if map_cell(m, cell) != cell {
                moved = true;
            }
        }
        if moved {
            scratch.moved_rows.push(r as u32);
            for c in 0..n_keys {
                let cell = part.key_cols[c][r];
                let mapped = match kmaps[c] {
                    Some(m) => map_cell(m, cell),
                    None => cell,
                };
                scratch.delta_keys[c].push(mapped);
            }
            if has_out {
                let cell = part.out_col[r];
                let mapped = match out_map {
                    Some(m) => map_cell(m, cell),
                    None => cell,
                };
                scratch.delta_out.push(mapped);
            }
        }
    }

    if let Some((a, b)) = part.schema.commutative {
        let n_m = scratch.moved_rows.len();
        let (left, right) = scratch.delta_keys.split_at_mut(b);
        let ca = &mut left[a];
        let cb = &mut right[0];
        for i in 0..n_m {
            if ca[i] > cb[i] {
                std::mem::swap(&mut ca[i], &mut cb[i]);
            }
        }
    }
    !scratch.moved_rows.is_empty()
}

#[inline(always)]
fn map_cell(map: &[u32], id: u32) -> u32 {
    if (id as usize) < map.len() {
        map[id as usize]
    } else {
        id
    }
}

#[inline]
fn col_remap<'a>(
    ty: Type,
    uf_flat: &'a [u32],
    list_map: Option<&'a [u32]>,
    opt_map: Option<&'a [u32]>,
) -> Option<&'a [u32]> {
    match ty {
        Type::Node if !uf_flat.is_empty() => Some(uf_flat),
        Type::NodeList => list_map,
        Type::NodeOption => opt_map,
        _ => None,
    }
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
    col_types: &[Type],
    ints: &mut Interner<i64>,
    old: &[u32],
    new: &[u32],
    out: &mut [u32],
) -> Result<bool, Error> {
    if old == new && !matches!(policy, MergePolicy::Sum) {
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
            for (i, ((dst, &o), &n)) in out.iter_mut().zip(old.iter()).zip(new.iter()).enumerate() {
                let m = if col_types.get(i).copied() == Some(Type::Int) {
                    let ov = ints.get(o).copied().unwrap_or(0);
                    let nv = ints.get(n).copied().unwrap_or(0);
                    if nv < ov { n } else { o }
                } else {
                    o.min(n)
                };
                *dst = m;
                changed |= m != o;
            }
            Ok(changed)
        }
        MergePolicy::Max => {
            let mut changed = false;
            for (i, ((dst, &o), &n)) in out.iter_mut().zip(old.iter()).zip(new.iter()).enumerate() {
                let m = if col_types.get(i).copied() == Some(Type::Int) {
                    let ov = ints.get(o).copied().unwrap_or(0);
                    let nv = ints.get(n).copied().unwrap_or(0);
                    if nv > ov { n } else { o }
                } else {
                    o.max(n)
                };
                *dst = m;
                changed |= m != o;
            }
            Ok(changed)
        }
        MergePolicy::Sum => {
            let mut changed = false;
            for (i, ((dst, &o), &n)) in out.iter_mut().zip(old.iter()).zip(new.iter()).enumerate() {
                let m = if col_types.get(i).copied() == Some(Type::Int) {
                    let ov = ints.get(o).copied().unwrap_or(0);
                    let nv = ints.get(n).copied().unwrap_or(0);
                    if nv == 0 {
                        o
                    } else {
                        ints.intern(ov.saturating_add(nv))
                    }
                } else {
                    o.saturating_add(n)
                };
                *dst = m;
                changed |= m != o;
            }
            Ok(changed)
        }
        MergePolicy::Custom(f) => Ok(f(old, new, out)),
    }
}
