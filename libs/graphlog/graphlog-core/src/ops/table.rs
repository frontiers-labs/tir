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
        let (row, out_val, changed) =
            merge_into_existing(part, uf, existing, out, payload, hash, ts)?;
        return Ok((row, out_val, changed));
    }

    let out_opt = match (part.schema.out_type, out) {
        (Some(_), Some(v)) => Some(v),
        (Some(Type::Node), None) => Some(uf.make_set()),
        (Some(_), None) => Some(0),
        (None, _) => None,
    };
    let row_id = part.push_row(canon_keys, out_opt, payload, hash, ts);
    Ok((row_id, out_opt.unwrap_or(0), true))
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
    scratch: &mut Vec<u32>,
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

    // SIMD scan joinable columns (`key_cols` + `out_col`) with `select_moved` to find only
    // live rows whose canonical ID changed.
    let raw_len = part.live.len();
    let mut marked = vec![0u64; raw_len.div_ceil(64)];
    let mut any_moved = false;
    let uf_flat = uf.flat();

    let mut mark_col = |col: &[u32], map: &[u32]| {
        if col.is_empty() || map.is_empty() {
            return;
        }
        scratch.clear();
        tir_adt::simd::select_moved(col, map, scratch);
        for &idx in scratch.iter() {
            let r = idx as usize;
            if part.live[r] != 0 {
                marked[r / 64] |= 1u64 << (r & 63);
                any_moved = true;
            }
        }
    };

    for (col_idx, &ty) in part.schema.key_types.iter().enumerate() {
        match ty {
            Type::Node => mark_col(&part.key_cols[col_idx], uf_flat),
            Type::NodeList => {
                if let Some(m) = list_map {
                    mark_col(&part.key_cols[col_idx], m);
                }
            }
            Type::NodeOption => {
                if let Some(m) = opt_map {
                    mark_col(&part.key_cols[col_idx], m);
                }
            }
            _ => {}
        }
    }
    match part.schema.out_type {
        Some(Type::Node) => mark_col(&part.out_col, uf_flat),
        Some(Type::NodeList) => {
            if let Some(m) = list_map {
                mark_col(&part.out_col, m);
            }
        }
        Some(Type::NodeOption) => {
            if let Some(m) = opt_map {
                mark_col(&part.out_col, m);
            }
        }
        _ => {}
    }

    if !any_moved {
        part.maybe_compact();
        return Ok(false);
    }

    let mut moved_rows = Vec::new();
    for (word_idx, &bits_val) in marked.iter().enumerate() {
        let mut bits = bits_val;
        while bits != 0 {
            let r = (word_idx * 64) + bits.trailing_zeros() as usize;
            moved_rows.push(r as u32);
            bits &= bits - 1;
        }
    }

    let n_moved = moved_rows.len();
    let n_keys = part.key_cols.len();
    let n_payload = part.payload_cols.len();
    let mut delta_keys: Vec<Vec<u32>> = (0..n_keys)
        .map(|col_idx| {
            let col = &part.key_cols[col_idx];
            let map_opt = match part.schema.key_types[col_idx] {
                Type::Node => Some(uf_flat),
                Type::NodeList => list_map,
                Type::NodeOption => opt_map,
                _ => None,
            };
            moved_rows
                .iter()
                .map(|&r| {
                    let cell = col[r as usize];
                    match map_opt {
                        Some(m) if (cell as usize) < m.len() => m[cell as usize],
                        _ => cell,
                    }
                })
                .collect()
        })
        .collect();

    if let Some((a, b)) = part.schema.commutative {
        let (left, right) = delta_keys.split_at_mut(b);
        let ca = &mut left[a];
        let cb = &mut right[0];
        for i in 0..n_moved {
            if ca[i] > cb[i] {
                std::mem::swap(&mut ca[i], &mut cb[i]);
            }
        }
    }

    let delta_out: Option<Vec<u32>> = part.schema.out_type.map(|out_ty| {
        let map_opt = match out_ty {
            Type::Node => Some(uf_flat),
            Type::NodeList => list_map,
            Type::NodeOption => opt_map,
            _ => None,
        };
        moved_rows
            .iter()
            .map(|&r| {
                let cell = part.out_col[r as usize];
                match map_opt {
                    Some(m) if (cell as usize) < m.len() => m[cell as usize],
                    _ => cell,
                }
            })
            .collect()
    });

    let delta_payload: Vec<Vec<u32>> = (0..n_payload)
        .map(|c| {
            let col = &part.payload_cols[c];
            moved_rows.iter().map(|&r| col[r as usize]).collect()
        })
        .collect();

    // Kill old rows and remove their old hash slots before re-inserting canonicalized rows.
    for &r in &moved_rows {
        part.kill_row(RowId(r));
    }

    let mut delta_hashes = vec![0u32; n_moved];
    if n_keys > 0 {
        let slices: Vec<&[u32]> = delta_keys.iter().map(Vec::as_slice).collect();
        tir_adt::simd::hash_rows(&slices, &mut delta_hashes);
    } else {
        delta_hashes.fill(tir_adt::simd::hash_row(&[]));
    }

    let mut key_buf = vec![0u32; n_keys];
    let mut pay_buf = vec![0u32; n_payload];
    for m in 0..n_moved {
        for c in 0..n_keys {
            key_buf[c] = delta_keys[c][m];
        }
        for c in 0..n_payload {
            pay_buf[c] = delta_payload[c][m];
        }
        let out_opt = delta_out.as_ref().map(|v| v[m]);
        let hash = delta_hashes[m];
        if let Some(existing) = part.hash_index.find(hash, &key_buf, &part.key_cols) {
            let _ = merge_into_existing(part, uf, existing, out_opt, &pay_buf, hash, ts)?;
        } else {
            part.push_row(&key_buf, out_opt, &pay_buf, hash, ts);
        }
    }

    part.maybe_compact();
    Ok(true)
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
