use std::collections::HashSet;
use std::sync::OnceLock;

use crate::node::{Partition, Table};
use crate::ops::join::{
    ResolvedTerm, StagedOp, compile_pattern_variants, match_pattern_seminaive,
    prepare_tries_seminaive,
};
use crate::ops::refine as refine_ops;
use crate::ops::table as table_ops;
use crate::types::{
    CtorId, Error, ExtractedArg, ExtractedTerm, Pattern, RowId, SaturateReport, Type,
};

/// Saturates `table` under `patterns` (up to `max_iters` rounds) using seminaive
/// EmptyHeaded WCOJ joins and SIMD batch union-find merges.
pub fn saturate(
    table: &mut Table,
    patterns: &[Pattern],
    max_iters: usize,
) -> Result<SaturateReport, Error> {
    let mut compiled = Vec::new();
    for p in patterns {
        compiled.extend(compile_pattern_variants(table, p)?);
    }

    table_ops::rebuild(table)?;

    let mut union_lhs = Vec::new();
    let mut union_rhs = Vec::new();
    let mut iterations = 0usize;
    let mut since_ts = 0u32;
    let mut refines_changed = true;

    while iterations < max_iters {
        iterations += 1;
        prepare_tries_seminaive(table, &compiled, since_ts, refines_changed)?;

        let mut outputs = Vec::with_capacity(compiled.len());
        union_lhs.clear();
        union_rhs.clear();
        for cp in &compiled {
            let out = match_pattern_seminaive(table, cp, since_ts, refines_changed)?;
            union_lhs.extend_from_slice(&out.union_lhs);
            union_rhs.extend_from_slice(&out.union_rhs);
            outputs.push(out);
        }

        let prev_refines_ver = table.refinements.version;
        table.timestamp = table.timestamp.saturating_add(1);
        let next_since_ts = table.timestamp;

        let mut changed = table_ops::union_batch(table, &union_lhs, &union_rhs);

        for out in outputs {
            for m in out.staged {
                let mut slots = vec![0u32; m.n_slots];
                for op in m.ops {
                    match op {
                        StagedOp::Insert {
                            ctor,
                            keys,
                            out: out_val,
                            payload,
                            bind_out,
                        } => {
                            let eval = |t: ResolvedTerm| match t {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(s) => slots[s],
                            };
                            let rkeys: Vec<u32> = keys.into_iter().map(eval).collect();
                            let rout = out_val.map(eval);
                            let rpay: Vec<u32> = payload.into_iter().map(eval).collect();
                            let (_, val, did_change) =
                                table_ops::insert_tracked(table, ctor, &rkeys, rout, &rpay)?;
                            changed |= did_change;
                            if let Some(s) = bind_out {
                                slots[s] = val;
                            }
                        }
                        StagedOp::Union { lhs, rhs } => {
                            let a = match lhs {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(s) => slots[s],
                            };
                            let b = match rhs {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(s) => slots[s],
                            };
                            let ra = table_ops::find(table, a);
                            let rb = table_ops::find(table, b);
                            if ra != rb {
                                table_ops::union(table, ra, rb);
                                changed = true;
                            }
                        }
                        StagedOp::Refine { spec, refined } => {
                            let s = match spec {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(slot) => slots[slot],
                            };
                            let r = match refined {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(slot) => slots[slot],
                            };
                            changed |= refine_ops::refine(table, s, r);
                        }
                    }
                }
            }
        }

        let rebuilt = table_ops::rebuild(table)?;
        since_ts = next_since_ts;
        refines_changed = table.refinements.version != prev_refines_ver;

        if !changed && !rebuilt {
            for part in &mut table.partitions {
                part.clear_deltas();
            }
            return Ok(SaturateReport {
                iterations,
                saturated: true,
            });
        }
    }

    for part in &mut table.partitions {
        part.clear_deltas();
    }
    Ok(SaturateReport {
        iterations,
        saturated: false,
    })
}

#[derive(Clone, Copy)]
enum Winner {
    Ctor(CtorId, RowId),
    RefinedTo(u32),
}

/// Extracts a minimum-cost [`ExtractedTerm`] for `root` from `table` using SIMD-vectorized
/// SSSP cost relaxation over e-classes and directed refinement edges.
pub fn extract(table: &mut Table, root: u32) -> Result<ExtractedTerm, Error> {
    let mut terms = extract_many(table, &[root])?;
    Ok(terms.remove(0))
}

/// Extracts minimum-cost [`ExtractedTerm`]s for all `roots` sharing one SIMD SSSP pass.
pub fn extract_many(table: &mut Table, roots: &[u32]) -> Result<Vec<ExtractedTerm>, Error> {
    table_ops::rebuild(table)?;
    let canon_roots: Vec<u32> = roots.iter().map(|&r| table_ops::find(table, r)).collect();

    let mut costs = vec![u32::MAX; table.uf.len()];

    // Pre-classify each constructor partition so the SIMD SSSP loop does zero per-round work.
    let node_cols_per_part: Vec<Option<(Vec<usize>, bool)>> = table
        .partitions
        .iter()
        .map(|part| {
            if part.schema().out_type != Some(Type::Node) || part.is_empty() {
                return None;
            }
            let mut node_cols = Vec::new();
            let mut has_containers = false;
            for (c, &ty) in part.schema().key_types.iter().enumerate() {
                match ty {
                    Type::Node => node_cols.push(c),
                    Type::NodeList | Type::NodeOption => has_containers = true,
                    _ => {}
                }
            }
            Some((node_cols, has_containers))
        })
        .collect();

    let kset = sssp_kernels();
    loop {
        let mut changed = false;
        for (idx, meta) in node_cols_per_part.iter().enumerate() {
            let Some((node_cols, has_containers)) = meta else {
                continue;
            };
            let part = &table.partitions[idx];
            if *has_containers {
                changed |= relax_partition_general(table, part, &mut costs);
            } else {
                changed |= relax_partition_simd(kset, part, node_cols, &mut costs);
            }
        }

        // Directed refinement relaxation: `spec ⊒ refined` lets `spec` take `refined`'s cost.
        if !table.refinements.is_empty() {
            for (spec, targets) in table.refinements.adj.iter().enumerate() {
                let mut cur = costs[spec];
                for &refined in targets {
                    let rc = costs[refined as usize];
                    if rc < cur {
                        cur = rc;
                        costs[spec] = rc;
                        changed = true;
                    }
                }
            }
        }

        if !changed {
            break;
        }
    }

    for &rc in &canon_roots {
        if costs.get(rc as usize).copied().unwrap_or(u32::MAX) == u32::MAX {
            return Err(Error::Unextractable { id: rc });
        }
    }

    let winners = select_winners(table, &costs);
    let mut visiting = HashSet::new();
    let mut results = Vec::with_capacity(canon_roots.len());
    for &rc in &canon_roots {
        visiting.clear();
        results.push(build_extracted(table, rc, &costs, &winners, &mut visiting)?);
    }
    Ok(results)
}

fn relax_partition_simd(
    kset: &SsspKernels,
    part: &Partition,
    node_cols: &[usize],
    costs: &mut [u32],
) -> bool {
    let len = part.live.len();
    let base_cost = part.schema().cost;
    let out_col = &part.out_col;
    let live = &part.live;
    match node_cols {
        [] => unsafe {
            (kset.relax_0)(
                base_cost,
                out_col.as_ptr(),
                live.as_ptr(),
                len,
                costs.as_mut_ptr(),
                costs.len(),
            )
        },
        [c0] => unsafe {
            (kset.relax_1)(
                base_cost,
                part.key_cols[*c0].as_ptr(),
                out_col.as_ptr(),
                live.as_ptr(),
                len,
                costs.as_mut_ptr(),
                costs.len(),
            )
        },
        [c0, c1] => unsafe {
            (kset.relax_2)(
                base_cost,
                part.key_cols[*c0].as_ptr(),
                part.key_cols[*c1].as_ptr(),
                out_col.as_ptr(),
                live.as_ptr(),
                len,
                costs.as_mut_ptr(),
                costs.len(),
            )
        },
        _ => relax_partition_k_node(part, node_cols, costs),
    }
}

fn relax_partition_k_node(part: &Partition, node_cols: &[usize], costs: &mut [u32]) -> bool {
    let base_cost = part.schema().cost;
    let mut changed = false;
    for row in part.live_rows() {
        let r = row.0 as usize;
        let mut sum = base_cost;
        let mut finite = true;
        for &c in node_cols {
            let child_cost = costs[part.key_cols[c][r] as usize];
            if child_cost == u32::MAX {
                finite = false;
                break;
            }
            sum = sum.saturating_add(child_cost);
        }
        if !finite {
            continue;
        }
        let ec = part.out_col[r] as usize;
        if sum < costs[ec] {
            costs[ec] = sum;
            changed = true;
        }
    }
    changed
}

fn relax_partition_general(table: &Table, part: &Partition, costs: &mut [u32]) -> bool {
    let mut changed = false;
    for row in part.live_rows() {
        let Some(ec) = part.output(row) else {
            continue;
        };
        if let Some(sum) = row_cost_plain(table, part, row, costs)
            && sum < costs[ec as usize]
        {
            costs[ec as usize] = sum;
            changed = true;
        }
    }
    changed
}

fn select_winners(table: &Table, final_costs: &[u32]) -> Vec<Option<Winner>> {
    let mut winners: Vec<Option<Winner>> = vec![None; final_costs.len()];
    for (idx, part) in table.partitions.iter().enumerate() {
        if part.schema().out_type != Some(Type::Node) {
            continue;
        }
        for row in part.live_rows() {
            let Some(ec) = part.output(row) else {
                continue;
            };
            let target = final_costs[ec as usize];
            if target == u32::MAX || winners[ec as usize].is_some() {
                continue;
            }
            if row_cost_plain(table, part, row, final_costs) == Some(target) {
                winners[ec as usize] = Some(Winner::Ctor(CtorId(idx as u32), row));
            }
        }
    }
    if !table.refinements.is_empty() {
        for (spec, targets) in table.refinements.adj.iter().enumerate() {
            let target = final_costs[spec];
            if target == u32::MAX || winners[spec].is_some() {
                continue;
            }
            for &refined in targets {
                if final_costs[refined as usize] == target {
                    winners[spec] = Some(Winner::RefinedTo(refined));
                    break;
                }
            }
        }
    }
    winners
}

fn row_cost_plain(table: &Table, part: &Partition, row: RowId, costs: &[u32]) -> Option<u32> {
    let mut sum = part.schema().cost;
    for (c_idx, &ty) in part.schema().key_types.iter().enumerate() {
        let val = part.key(row, c_idx);
        sum = sum.saturating_add(arg_cost_plain(table, ty, val, costs)?);
    }
    Some(sum)
}

fn arg_cost_plain(table: &Table, ty: Type, val: u32, costs: &[u32]) -> Option<u32> {
    match ty {
        Type::Node => {
            let c = costs[val as usize];
            (c != u32::MAX).then_some(c)
        }
        Type::NodeList => {
            let elems = table.resolve_node_list(val)?;
            let mut total = 0u32;
            for &e in elems {
                let c = costs[e as usize];
                if c == u32::MAX {
                    return None;
                }
                total = total.saturating_add(c);
            }
            Some(total)
        }
        Type::NodeOption => match table.resolve_node_option(val)? {
            Some(e) => {
                let c = costs[e as usize];
                (c != u32::MAX).then_some(c)
            }
            None => Some(0),
        },
        _ => Some(0),
    }
}

fn build_extracted(
    table: &Table,
    ec: u32,
    costs: &[u32],
    winners: &[Option<Winner>],
    visiting: &mut HashSet<u32>,
) -> Result<ExtractedTerm, Error> {
    if !visiting.insert(ec) {
        return Err(Error::Unextractable { id: ec });
    }
    let winner = winners[ec as usize].ok_or(Error::Unextractable { id: ec })?;
    let res = match winner {
        Winner::RefinedTo(target) => build_extracted(table, target, costs, winners, visiting)?,
        Winner::Ctor(ctor, row) => {
            let part = &table.partitions[ctor.0 as usize];
            let mut children = Vec::with_capacity(part.n_keys());
            for (c_idx, &ty) in part.schema().key_types.iter().enumerate() {
                let val = part.key(row, c_idx);
                children.push(build_extracted_arg(
                    table, ty, val, costs, winners, visiting,
                )?);
            }
            ExtractedTerm {
                ctor,
                row,
                eclass: ec,
                cost: costs[ec as usize],
                children,
            }
        }
    };
    visiting.remove(&ec);
    Ok(res)
}

fn build_extracted_arg(
    table: &Table,
    ty: Type,
    val: u32,
    costs: &[u32],
    winners: &[Option<Winner>],
    visiting: &mut HashSet<u32>,
) -> Result<ExtractedArg, Error> {
    match ty {
        Type::Node => Ok(ExtractedArg::Term(Box::new(build_extracted(
            table, val, costs, winners, visiting,
        )?))),
        Type::NodeList => {
            let elems = table.resolve_node_list(val).unwrap_or(&[]);
            let mut out = Vec::with_capacity(elems.len());
            for &e in elems {
                out.push(build_extracted(table, e, costs, winners, visiting)?);
            }
            Ok(ExtractedArg::List(out))
        }
        Type::NodeOption => match table.resolve_node_option(val).flatten() {
            Some(e) => Ok(ExtractedArg::NodeOption(Some(Box::new(build_extracted(
                table, e, costs, winners, visiting,
            )?)))),
            None => Ok(ExtractedArg::NodeOption(None)),
        },
        Type::ScalarOption => Ok(ExtractedArg::ScalarOption(
            table.resolve_scalar_option(val).flatten(),
        )),
        _ => Ok(ExtractedArg::Scalar(val)),
    }
}

struct SsspKernels {
    relax_0: unsafe fn(
        base: u32,
        out_col: *const u32,
        live: *const u8,
        len: usize,
        costs: *mut u32,
        clen: usize,
    ) -> bool,
    relax_1: unsafe fn(
        base: u32,
        k0: *const u32,
        out_col: *const u32,
        live: *const u8,
        len: usize,
        costs: *mut u32,
        clen: usize,
    ) -> bool,
    relax_2: unsafe fn(
        base: u32,
        k0: *const u32,
        k1: *const u32,
        out_col: *const u32,
        live: *const u8,
        len: usize,
        costs: *mut u32,
        clen: usize,
    ) -> bool,
}

fn sssp_kernels() -> &'static SsspKernels {
    static SELECTED: OnceLock<&'static SsspKernels> = OnceLock::new();
    SELECTED.get_or_init(|| {
        #[cfg(target_arch = "x86_64")]
        {
            if std::is_x86_feature_detected!("avx512f")
                && std::is_x86_feature_detected!("avx512cd")
                && std::is_x86_feature_detected!("avx512bw")
                && std::is_x86_feature_detected!("avx512vl")
            {
                return &sssp_x86::AVX512;
            }
            if std::is_x86_feature_detected!("avx2") {
                return &sssp_x86::AVX2;
            }
        }
        &SSSP_SCALAR
    })
}

static SSSP_SCALAR: SsspKernels = SsspKernels {
    relax_0: sssp_scalar::relax_0,
    relax_1: sssp_scalar::relax_1,
    relax_2: sssp_scalar::relax_2,
};

mod sssp_scalar {
    pub(super) unsafe fn relax_0(
        base: u32,
        out_col: *const u32,
        live: *const u8,
        len: usize,
        costs: *mut u32,
        clen: usize,
    ) -> bool {
        let mut changed = false;
        for i in 0..len {
            if unsafe { *live.add(i) } == 0 {
                continue;
            }
            let ec = unsafe { *out_col.add(i) } as usize;
            if ec < clen {
                let slot = unsafe { &mut *costs.add(ec) };
                if base < *slot {
                    *slot = base;
                    changed = true;
                }
            }
        }
        changed
    }

    pub(super) unsafe fn relax_1(
        base: u32,
        k0: *const u32,
        out_col: *const u32,
        live: *const u8,
        len: usize,
        costs: *mut u32,
        clen: usize,
    ) -> bool {
        let mut changed = false;
        for i in 0..len {
            if unsafe { *live.add(i) } == 0 {
                continue;
            }
            let a = unsafe { *k0.add(i) } as usize;
            let ec = unsafe { *out_col.add(i) } as usize;
            if a >= clen || ec >= clen {
                continue;
            }
            let ca = unsafe { *costs.add(a) };
            if ca == u32::MAX {
                continue;
            }
            let cand = base.saturating_add(ca);
            let slot = unsafe { &mut *costs.add(ec) };
            if cand < *slot {
                *slot = cand;
                changed = true;
            }
        }
        changed
    }

    #[expect(clippy::too_many_arguments)]
    pub(super) unsafe fn relax_2(
        base: u32,
        k0: *const u32,
        k1: *const u32,
        out_col: *const u32,
        live: *const u8,
        len: usize,
        costs: *mut u32,
        clen: usize,
    ) -> bool {
        let mut changed = false;
        for i in 0..len {
            if unsafe { *live.add(i) } == 0 {
                continue;
            }
            let a = unsafe { *k0.add(i) } as usize;
            let b = unsafe { *k1.add(i) } as usize;
            let ec = unsafe { *out_col.add(i) } as usize;
            if a >= clen || b >= clen || ec >= clen {
                continue;
            }
            let ca = unsafe { *costs.add(a) };
            let cb = unsafe { *costs.add(b) };
            if ca == u32::MAX || cb == u32::MAX {
                continue;
            }
            let cand = base.saturating_add(ca).saturating_add(cb);
            let slot = unsafe { &mut *costs.add(ec) };
            if cand < *slot {
                *slot = cand;
                changed = true;
            }
        }
        changed
    }
}

#[cfg(target_arch = "x86_64")]
mod sssp_x86 {
    use std::arch::x86_64::*;

    use super::{SsspKernels, sssp_scalar};

    pub(super) static AVX512: SsspKernels = SsspKernels {
        relax_0: avx512::relax_0,
        relax_1: avx512::relax_1,
        relax_2: avx512::relax_2,
    };

    pub(super) static AVX2: SsspKernels = SsspKernels {
        relax_0: avx2::relax_0,
        relax_1: avx2::relax_1,
        relax_2: avx2::relax_2,
    };

    mod avx512 {
        use super::*;

        const LANES: usize = 16;

        #[inline]
        #[target_feature(enable = "avx512f")]
        fn sat_add_u32(a: __m512i, b: __m512i, inf: __m512i) -> __m512i {
            let sum = _mm512_add_epi32(a, b);
            let overflow = _mm512_cmplt_epu32_mask(sum, a);
            _mm512_mask_mov_epi32(sum, overflow, inf)
        }

        // Conflict-detected masked scatter of `cand < costs[ec]`, resolving same-`ec`
        // lanes iteratively via AVX-512CD `vpconflictd` + `vptestnmd` so the minimum wins.
        #[inline]
        #[target_feature(enable = "avx512f,avx512cd")]
        unsafe fn scatter_min(
            costs: *mut u32,
            ec: __m512i,
            cand: __m512i,
            mut better: u16,
            inf: __m512i,
        ) {
            let conflicts = _mm512_maskz_conflict_epi32(better, ec);
            while better != 0 {
                let ready = _mm512_mask_testn_epi32_mask(
                    better,
                    conflicts,
                    _mm512_set1_epi32(i32::from(better)),
                );
                unsafe { _mm512_mask_i32scatter_epi32::<4>(costs.cast(), ready, ec, cand) };
                better &= !ready;
                if better != 0 {
                    let cur =
                        unsafe { _mm512_mask_i32gather_epi32::<4>(inf, better, ec, costs.cast()) };
                    better = _mm512_mask_cmplt_epu32_mask(better, cand, cur);
                }
            }
        }

        #[target_feature(enable = "avx512f,avx512cd,avx512bw,avx512vl")]
        pub(super) unsafe fn relax_0(
            base: u32,
            out_col: *const u32,
            live: *const u8,
            len: usize,
            costs: *mut u32,
            clen: usize,
        ) -> bool {
            let vbase = _mm512_set1_epi32(base as i32);
            let vclen = _mm512_set1_epi32(clen.min(i32::MAX as usize) as i32);
            let inf = _mm512_set1_epi32(-1);
            let zero128 = _mm_setzero_si128();
            let mut changed = false;
            let mut i = 0;

            while i + LANES <= len {
                let lmask =
                    _mm_cmpneq_epi8_mask(unsafe { _mm_loadu_si128(live.add(i).cast()) }, zero128);
                if lmask != 0 {
                    let ec = unsafe { _mm512_loadu_si512(out_col.add(i).cast()) };
                    let active = lmask & _mm512_cmplt_epu32_mask(ec, vclen);
                    let old =
                        unsafe { _mm512_mask_i32gather_epi32::<4>(inf, active, ec, costs.cast()) };
                    let better = _mm512_mask_cmplt_epu32_mask(active, vbase, old);
                    if better != 0 {
                        unsafe { scatter_min(costs, ec, vbase, better, inf) };
                        changed = true;
                    }
                }
                i += LANES;
            }
            if i < len {
                changed |= unsafe {
                    sssp_scalar::relax_0(base, out_col.add(i), live.add(i), len - i, costs, clen)
                };
            }
            changed
        }

        #[target_feature(enable = "avx512f,avx512cd,avx512bw,avx512vl")]
        pub(super) unsafe fn relax_1(
            base: u32,
            k0: *const u32,
            out_col: *const u32,
            live: *const u8,
            len: usize,
            costs: *mut u32,
            clen: usize,
        ) -> bool {
            let vbase = _mm512_set1_epi32(base as i32);
            let vclen = _mm512_set1_epi32(clen.min(i32::MAX as usize) as i32);
            let inf = _mm512_set1_epi32(-1);
            let zero128 = _mm_setzero_si128();
            let mut changed = false;
            let mut i = 0;

            while i + LANES <= len {
                let lmask =
                    _mm_cmpneq_epi8_mask(unsafe { _mm_loadu_si128(live.add(i).cast()) }, zero128);
                if lmask != 0 {
                    let a = unsafe { _mm512_loadu_si512(k0.add(i).cast()) };
                    let ec = unsafe { _mm512_loadu_si512(out_col.add(i).cast()) };
                    let active = lmask
                        & _mm512_cmplt_epu32_mask(a, vclen)
                        & _mm512_cmplt_epu32_mask(ec, vclen);
                    let ca =
                        unsafe { _mm512_mask_i32gather_epi32::<4>(inf, active, a, costs.cast()) };
                    let finite = _mm512_mask_cmpneq_epu32_mask(active, ca, inf);
                    if finite != 0 {
                        let cand = sat_add_u32(vbase, ca, inf);
                        let old = unsafe {
                            _mm512_mask_i32gather_epi32::<4>(inf, finite, ec, costs.cast())
                        };
                        let better = _mm512_mask_cmplt_epu32_mask(finite, cand, old);
                        if better != 0 {
                            unsafe { scatter_min(costs, ec, cand, better, inf) };
                            changed = true;
                        }
                    }
                }
                i += LANES;
            }
            if i < len {
                changed |= unsafe {
                    sssp_scalar::relax_1(
                        base,
                        k0.add(i),
                        out_col.add(i),
                        live.add(i),
                        len - i,
                        costs,
                        clen,
                    )
                };
            }
            changed
        }

        #[expect(clippy::too_many_arguments)]
        #[target_feature(enable = "avx512f,avx512cd,avx512bw,avx512vl")]
        pub(super) unsafe fn relax_2(
            base: u32,
            k0: *const u32,
            k1: *const u32,
            out_col: *const u32,
            live: *const u8,
            len: usize,
            costs: *mut u32,
            clen: usize,
        ) -> bool {
            let vbase = _mm512_set1_epi32(base as i32);
            let vclen = _mm512_set1_epi32(clen.min(i32::MAX as usize) as i32);
            let inf = _mm512_set1_epi32(-1);
            let zero128 = _mm_setzero_si128();
            let mut changed = false;
            let mut i = 0;

            while i + LANES <= len {
                let lmask =
                    _mm_cmpneq_epi8_mask(unsafe { _mm_loadu_si128(live.add(i).cast()) }, zero128);
                if lmask != 0 {
                    let a = unsafe { _mm512_loadu_si512(k0.add(i).cast()) };
                    let b = unsafe { _mm512_loadu_si512(k1.add(i).cast()) };
                    let ec = unsafe { _mm512_loadu_si512(out_col.add(i).cast()) };
                    let active = lmask
                        & _mm512_cmplt_epu32_mask(a, vclen)
                        & _mm512_cmplt_epu32_mask(b, vclen)
                        & _mm512_cmplt_epu32_mask(ec, vclen);
                    let ca =
                        unsafe { _mm512_mask_i32gather_epi32::<4>(inf, active, a, costs.cast()) };
                    let cb =
                        unsafe { _mm512_mask_i32gather_epi32::<4>(inf, active, b, costs.cast()) };
                    let finite = _mm512_mask_cmpneq_epu32_mask(active, ca, inf)
                        & _mm512_mask_cmpneq_epu32_mask(active, cb, inf);
                    if finite != 0 {
                        let cand = sat_add_u32(sat_add_u32(vbase, ca, inf), cb, inf);
                        let old = unsafe {
                            _mm512_mask_i32gather_epi32::<4>(inf, finite, ec, costs.cast())
                        };
                        let better = _mm512_mask_cmplt_epu32_mask(finite, cand, old);
                        if better != 0 {
                            unsafe { scatter_min(costs, ec, cand, better, inf) };
                            changed = true;
                        }
                    }
                }
                i += LANES;
            }
            if i < len {
                changed |= unsafe {
                    sssp_scalar::relax_2(
                        base,
                        k0.add(i),
                        k1.add(i),
                        out_col.add(i),
                        live.add(i),
                        len - i,
                        costs,
                        clen,
                    )
                };
            }
            changed
        }
    }

    mod avx2 {
        use super::*;

        const LANES: usize = 8;

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn relax_0(
            base: u32,
            out_col: *const u32,
            live: *const u8,
            len: usize,
            costs: *mut u32,
            clen: usize,
        ) -> bool {
            let limit = clen.min(i32::MAX as usize) as u32;
            let mut changed = false;
            let mut i = 0;
            while i + LANES <= len {
                let mut ecs = [0u32; LANES];
                let mut flags = [0u8; LANES];
                unsafe {
                    std::ptr::copy_nonoverlapping(out_col.add(i), ecs.as_mut_ptr(), LANES);
                    std::ptr::copy_nonoverlapping(live.add(i), flags.as_mut_ptr(), LANES);
                }
                if flags.iter().all(|&f| f != 0) && ecs.iter().all(|&e| e < limit) {
                    let vec = unsafe { _mm256_loadu_si256(ecs.as_ptr().cast()) };
                    let old = unsafe { _mm256_i32gather_epi32::<4>(costs.cast(), vec) };
                    let mut old_arr = [0u32; LANES];
                    unsafe { _mm256_storeu_si256(old_arr.as_mut_ptr().cast(), old) };
                    for lane in 0..LANES {
                        if base < old_arr[lane] {
                            let slot = unsafe { &mut *costs.add(ecs[lane] as usize) };
                            if base < *slot {
                                *slot = base;
                                changed = true;
                            }
                        }
                    }
                } else {
                    changed |= unsafe {
                        sssp_scalar::relax_0(base, out_col.add(i), live.add(i), LANES, costs, clen)
                    };
                }
                i += LANES;
            }
            if i < len {
                changed |= unsafe {
                    sssp_scalar::relax_0(base, out_col.add(i), live.add(i), len - i, costs, clen)
                };
            }
            changed
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn relax_1(
            base: u32,
            k0: *const u32,
            out_col: *const u32,
            live: *const u8,
            len: usize,
            costs: *mut u32,
            clen: usize,
        ) -> bool {
            let limit = clen.min(i32::MAX as usize) as u32;
            let mut changed = false;
            let mut i = 0;
            while i + LANES <= len {
                let mut a_arr = [0u32; LANES];
                let mut ecs = [0u32; LANES];
                let mut flags = [0u8; LANES];
                unsafe {
                    std::ptr::copy_nonoverlapping(k0.add(i), a_arr.as_mut_ptr(), LANES);
                    std::ptr::copy_nonoverlapping(out_col.add(i), ecs.as_mut_ptr(), LANES);
                    std::ptr::copy_nonoverlapping(live.add(i), flags.as_mut_ptr(), LANES);
                }
                if flags.iter().all(|&f| f != 0)
                    && a_arr.iter().all(|&v| v < limit)
                    && ecs.iter().all(|&e| e < limit)
                {
                    let va = unsafe { _mm256_loadu_si256(a_arr.as_ptr().cast()) };
                    let vec = unsafe { _mm256_loadu_si256(ecs.as_ptr().cast()) };
                    let ca = unsafe { _mm256_i32gather_epi32::<4>(costs.cast(), va) };
                    let old = unsafe { _mm256_i32gather_epi32::<4>(costs.cast(), vec) };
                    let mut ca_arr = [0u32; LANES];
                    let mut old_arr = [0u32; LANES];
                    unsafe {
                        _mm256_storeu_si256(ca_arr.as_mut_ptr().cast(), ca);
                        _mm256_storeu_si256(old_arr.as_mut_ptr().cast(), old);
                    }
                    for lane in 0..LANES {
                        if ca_arr[lane] != u32::MAX {
                            let cand = base.saturating_add(ca_arr[lane]);
                            if cand < old_arr[lane] {
                                let slot = unsafe { &mut *costs.add(ecs[lane] as usize) };
                                if cand < *slot {
                                    *slot = cand;
                                    changed = true;
                                }
                            }
                        }
                    }
                } else {
                    changed |= unsafe {
                        sssp_scalar::relax_1(
                            base,
                            k0.add(i),
                            out_col.add(i),
                            live.add(i),
                            LANES,
                            costs,
                            clen,
                        )
                    };
                }
                i += LANES;
            }
            if i < len {
                changed |= unsafe {
                    sssp_scalar::relax_1(
                        base,
                        k0.add(i),
                        out_col.add(i),
                        live.add(i),
                        len - i,
                        costs,
                        clen,
                    )
                };
            }
            changed
        }

        #[expect(clippy::too_many_arguments)]
        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn relax_2(
            base: u32,
            k0: *const u32,
            k1: *const u32,
            out_col: *const u32,
            live: *const u8,
            len: usize,
            costs: *mut u32,
            clen: usize,
        ) -> bool {
            let limit = clen.min(i32::MAX as usize) as u32;
            let mut changed = false;
            let mut i = 0;
            while i + LANES <= len {
                let mut a_arr = [0u32; LANES];
                let mut b_arr = [0u32; LANES];
                let mut ecs = [0u32; LANES];
                let mut flags = [0u8; LANES];
                unsafe {
                    std::ptr::copy_nonoverlapping(k0.add(i), a_arr.as_mut_ptr(), LANES);
                    std::ptr::copy_nonoverlapping(k1.add(i), b_arr.as_mut_ptr(), LANES);
                    std::ptr::copy_nonoverlapping(out_col.add(i), ecs.as_mut_ptr(), LANES);
                    std::ptr::copy_nonoverlapping(live.add(i), flags.as_mut_ptr(), LANES);
                }
                if flags.iter().all(|&f| f != 0)
                    && a_arr.iter().all(|&v| v < limit)
                    && b_arr.iter().all(|&v| v < limit)
                    && ecs.iter().all(|&e| e < limit)
                {
                    let va = unsafe { _mm256_loadu_si256(a_arr.as_ptr().cast()) };
                    let vb = unsafe { _mm256_loadu_si256(b_arr.as_ptr().cast()) };
                    let vec = unsafe { _mm256_loadu_si256(ecs.as_ptr().cast()) };
                    let ca = unsafe { _mm256_i32gather_epi32::<4>(costs.cast(), va) };
                    let cb = unsafe { _mm256_i32gather_epi32::<4>(costs.cast(), vb) };
                    let old = unsafe { _mm256_i32gather_epi32::<4>(costs.cast(), vec) };
                    let mut ca_arr = [0u32; LANES];
                    let mut cb_arr = [0u32; LANES];
                    let mut old_arr = [0u32; LANES];
                    unsafe {
                        _mm256_storeu_si256(ca_arr.as_mut_ptr().cast(), ca);
                        _mm256_storeu_si256(cb_arr.as_mut_ptr().cast(), cb);
                        _mm256_storeu_si256(old_arr.as_mut_ptr().cast(), old);
                    }
                    for lane in 0..LANES {
                        if ca_arr[lane] != u32::MAX && cb_arr[lane] != u32::MAX {
                            let cand = base
                                .saturating_add(ca_arr[lane])
                                .saturating_add(cb_arr[lane]);
                            if cand < old_arr[lane] {
                                let slot = unsafe { &mut *costs.add(ecs[lane] as usize) };
                                if cand < *slot {
                                    *slot = cand;
                                    changed = true;
                                }
                            }
                        }
                    }
                } else {
                    changed |= unsafe {
                        sssp_scalar::relax_2(
                            base,
                            k0.add(i),
                            k1.add(i),
                            out_col.add(i),
                            live.add(i),
                            LANES,
                            costs,
                            clen,
                        )
                    };
                }
                i += LANES;
            }
            if i < len {
                changed |= unsafe {
                    sssp_scalar::relax_2(
                        base,
                        k0.add(i),
                        k1.add(i),
                        out_col.add(i),
                        live.add(i),
                        len - i,
                        costs,
                        clen,
                    )
                };
            }
            changed
        }
    }
}
