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

    let mut owned_comm: Vec<Vec<u32>> = Vec::new();
    let canon_slices: Vec<&[u32]> = if let Some((a, b)) = part.schema.commutative {
        let mut ca = key_cols[a].to_vec();
        let mut cb = key_cols[b].to_vec();
        for i in 0..len {
            if ca[i] > cb[i] {
                std::mem::swap(&mut ca[i], &mut cb[i]);
            }
        }
        owned_comm.push(ca);
        owned_comm.push(cb);
        let mut slices = key_cols.to_vec();
        slices[a] = &owned_comm[0];
        slices[b] = &owned_comm[1];
        slices
    } else {
        key_cols.to_vec()
    };

    let mut hashes = vec![0u32; len];
    if n_keys > 0 {
        tir_adt::simd::hash_rows(&canon_slices, &mut hashes);
    } else {
        hashes.fill(tir_adt::simd::hash_row(&[]));
    }

    part.reserve_additional(len);
    if let Some(ref mut ob) = out_bound {
        ob.clear();
        ob.reserve(len);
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
    let pbuf: &mut [u32] = if n_pay <= 8 {
        &mut pay_buf[..n_pay]
    } else {
        pay_heap.resize(n_pay, 0);
        &mut pay_heap
    };

    let mut any_changed = false;
    const PREFETCH_DIST: usize = 16;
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
        let val = match part.hash_index.find_or_empty_slot(h, kbuf, &part.key_cols) {
            Ok(existing) => {
                let (_, out_val, changed) =
                    merge_into_existing(part, uf, existing, in_out, pbuf, h, ts)?;
                any_changed |= changed;
                out_val
            }
            Err(slot_idx) => {
                let out_opt = match (part.schema.out_type, in_out) {
                    (Some(_), Some(v)) => Some(v),
                    (Some(Type::Node), None) => Some(uf.make_set()),
                    (Some(_), None) => Some(0),
                    (None, _) => None,
                };
                part.push_row_at_slot(kbuf, out_opt, pbuf, h, slot_idx, ts);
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
        Ok(existing) => merge_into_existing(part, uf, existing, out, payload, hash, ts),
        Err(slot_idx) => {
            let out_opt = match (part.schema.out_type, out) {
                (Some(_), Some(v)) => Some(v),
                (Some(Type::Node), None) => Some(uf.make_set()),
                (Some(_), None) => Some(0),
                (None, _) => None,
            };
            let row_id = part.push_row_at_slot(canon_keys, out_opt, payload, hash, slot_idx, ts);
            Ok((row_id, out_opt.unwrap_or(0), true))
        }
    }
}

fn merge_into_existing(
    part: &mut Partition,
    uf: &mut UnionFind,
    row: RowId,
    incoming_out: Option<u32>,
    incoming_payload: &[u32],
    hash: u32,
    ts: u32,
) -> Result<(RowId, u32, bool), Error> {
    let r = row.0 as usize;
    let mut out_changed = false;
    let mut final_out = part.output(row);

    if let (Some(out_ty), Some(new_out)) = (part.schema.out_type, incoming_out) {
        let old_out = part.out_col[r];
        if out_ty.is_eq() {
            if old_out != new_out {
                let root = uf.union(old_out, new_out);
                if root != old_out {
                    final_out = Some(root);
                    out_changed = true;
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
                final_out = Some(merged[0]);
                out_changed = true;
            }
        }
    }

    let mut payload_changed = false;
    let mut merged_payload = Vec::new();
    if !part.payload_cols.is_empty() {
        let old_buf: Vec<u32> = part.payload_cols.iter().map(|c| c[r]).collect();
        merged_payload = old_buf.clone();
        if apply_merge(
            &part.schema.merge,
            &part.schema.name,
            &old_buf,
            incoming_payload,
            &mut merged_payload,
        )? {
            payload_changed = true;
        }
    }

    if out_changed {
        // Joinable `out_col` changed: kill old row and re-append at tail so `DenseTrie::merge`
        // and monotonic `timestamp` stay valid.
        let keys: Vec<u32> = part.key_cols.iter().map(|c| c[r]).collect();
        part.kill_row(row);
        let new_row = part.push_row(&keys, final_out, &merged_payload, hash, ts);
        return Ok((new_row, final_out.unwrap_or(0), true));
    }

    if payload_changed {
        for (col, &v) in part.payload_cols.iter_mut().zip(merged_payload.iter()) {
            col[r] = v;
        }
    }
    Ok((row, final_out.unwrap_or(0), payload_changed))
}

fn rebuild_partition(
    part: &mut Partition,
    uf: &mut UnionFind,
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
                let _ = merge_into_existing(part, uf, existing, out_opt, pbuf, hash, ts)?;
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
        for r in 0..raw_len {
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
        for r in 0..raw_len {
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
        for r in 0..raw_len {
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
