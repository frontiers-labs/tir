use crate::types::RowId;

/// EmptyHeaded hybrid representation of an ascending, duplicate-free set of `u32` values.
///
/// Stores up to 12 elements inline without heap allocation, switches to a sorted `Vec<u32>`
/// for larger sparse sets, and uses a 64-bit word bitset with O(1) rank metadata for dense
/// ranges, using `tir_adt::simd` for intersections.
#[derive(Clone, Debug)]
pub enum SetRepr {
    /// Inline sorted ascending distinct `u32` values (zero heap allocation, fits inside `Dense`).
    Inline {
        /// Active element count (`<= INLINE_CAP`).
        len: u8,
        /// Inline sorted values in `vals[..len]`.
        vals: [u32; INLINE_CAP],
    },
    /// Sorted ascending distinct `u32` values.
    Sparse(Vec<u32>),
    /// Packed bitset starting at `base_word * 64`, with cumulative popcounts per word
    /// for O(1) element rank lookup.
    Dense {
        /// First 64-bit word index covered by `words`.
        base_word: u32,
        /// Bitset words; bit `b` of `words[w]` represents `(base_word + w) * 64 + b`.
        words: Vec<u64>,
        /// Cumulative popcount strictly before word `w` (`prefix_pop[0] == 0`).
        prefix_pop: Vec<u32>,
        /// Total set bit count.
        len: u32,
    },
}

const INLINE_CAP: usize = 12;
// Switch to Dense when a range averages at least 16 elements per 64-bit word (>= 25% full).
const DENSE_MIN_LEN: usize = 16;
const DENSE_WORD_FACTOR: usize = 4;

impl SetRepr {
    /// Builds a hybrid `SetRepr` from an ascending slice of distinct `u32` values.
    pub fn from_sorted_unique(vals: &[u32]) -> Self {
        if vals.len() <= INLINE_CAP {
            let mut buf = [0u32; INLINE_CAP];
            buf[..vals.len()].copy_from_slice(vals);
            return Self::Inline {
                len: vals.len() as u8,
                vals: buf,
            };
        }
        if vals.len() < DENSE_MIN_LEN {
            return Self::Sparse(vals.to_vec());
        }
        let lo_word = vals[0] / 64;
        let hi_word = vals[vals.len() - 1] / 64;
        let n_words = (hi_word - lo_word + 1) as usize;
        if n_words.saturating_mul(DENSE_WORD_FACTOR) > vals.len() {
            return Self::Sparse(vals.to_vec());
        }
        let mut words = vec![0u64; n_words];
        for &v in vals {
            let w = (v / 64 - lo_word) as usize;
            let bit = v % 64;
            words[w] |= 1u64 << bit;
        }
        let mut prefix_pop = Vec::with_capacity(n_words);
        let mut acc = 0u32;
        for &word in &words {
            prefix_pop.push(acc);
            acc += word.count_ones();
        }
        Self::Dense {
            base_word: lo_word,
            words,
            prefix_pop,
            len: acc,
        }
    }

    #[inline]
    fn as_slice(&self) -> Option<&[u32]> {
        match self {
            Self::Inline { len, vals } => Some(&vals[..usize::from(*len)]),
            Self::Sparse(v) => Some(v.as_slice()),
            Self::Dense { .. } => None,
        }
    }

    /// Number of elements in the set.
    #[inline]
    pub fn len(&self) -> usize {
        match self {
            Self::Inline { len, .. } => usize::from(*len),
            Self::Sparse(v) => v.len(),
            Self::Dense { len, .. } => *len as usize,
        }
    }

    /// Returns `true` if the set contains no elements.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns `true` if `v` is a member of this set.
    #[inline]
    pub fn contains(&self, v: u32) -> bool {
        match self {
            Self::Inline { len, vals } => vals[..usize::from(*len)].binary_search(&v).is_ok(),
            Self::Sparse(vals) => vals.binary_search(&v).is_ok(),
            Self::Dense {
                base_word, words, ..
            } => {
                let w = v / 64;
                if w < *base_word {
                    return false;
                }
                let idx = (w - *base_word) as usize;
                idx < words.len() && ((words[idx] >> (v % 64)) & 1) != 0
            }
        }
    }

    /// Returns the 0-based ascending rank of `v` if present (O(1) for `Dense`).
    #[inline]
    pub fn position(&self, v: u32) -> Option<usize> {
        match self {
            Self::Inline { len, vals } => {
                let slice = &vals[..usize::from(*len)];
                if slice.len() == 1 {
                    if slice[0] == v { Some(0) } else { None }
                } else {
                    slice.binary_search(&v).ok()
                }
            }
            Self::Sparse(vals) => vals.binary_search(&v).ok(),
            Self::Dense {
                base_word,
                words,
                prefix_pop,
                ..
            } => {
                let w = v / 64;
                if w < *base_word {
                    return None;
                }
                let idx = (w - *base_word) as usize;
                if idx >= words.len() {
                    return None;
                }
                let bit = v % 64;
                let word = words[idx];
                if ((word >> bit) & 1) == 0 {
                    return None;
                }
                let below_mask = (1u64 << bit) - 1;
                Some((prefix_pop[idx] + (word & below_mask).count_ones()) as usize)
            }
        }
    }

    /// Appends all elements of this set in ascending order to `out`.
    pub fn push_all(&self, out: &mut Vec<u32>) {
        if let Some(vals) = self.as_slice() {
            out.extend_from_slice(vals);
            return;
        }
        if let Self::Dense {
            base_word, words, ..
        } = self
        {
            out.reserve(self.len());
            for (i, &word) in words.iter().enumerate() {
                let base = (base_word + i as u32) * 64;
                extract_bits(word, base, out);
            }
        }
    }

    /// Appends the sorted intersection of `self` and `other` to `out`.
    pub fn intersect(&self, other: &Self, out: &mut Vec<u32>, word_scratch: &mut Vec<u64>) {
        match (self.as_slice(), other.as_slice()) {
            (Some(a), Some(b)) => {
                tir_adt::simd::intersect_sorted(a, b, out);
            }
            (Some(s), None) => {
                for &v in s {
                    if other.contains(v) {
                        out.push(v);
                    }
                }
            }
            (None, Some(s)) => {
                for &v in s {
                    if self.contains(v) {
                        out.push(v);
                    }
                }
            }
            (None, None) => {
                if let (
                    Self::Dense {
                        base_word: ba,
                        words: wa,
                        ..
                    },
                    Self::Dense {
                        base_word: bb,
                        words: wb,
                        ..
                    },
                ) = (self, other)
                {
                    let start = (*ba).max(*bb);
                    let end_a = *ba + wa.len() as u32;
                    let end_b = *bb + wb.len() as u32;
                    let end = end_a.min(end_b);
                    if start >= end {
                        return;
                    }
                    let len = (end - start) as usize;
                    let off_a = (start - *ba) as usize;
                    let off_b = (start - *bb) as usize;
                    word_scratch.clear();
                    word_scratch.extend_from_slice(&wa[off_a..off_a + len]);
                    tir_adt::simd::and_words(word_scratch, &wb[off_b..off_b + len]);
                    for (i, &word) in word_scratch.iter().enumerate() {
                        if word != 0 {
                            let base = (start + i as u32) * 64;
                            extract_bits(word, base, out);
                        }
                    }
                }
            }
        }
    }

    /// Multi-way SIMD intersection across all `sets`, written ascending to `out`.
    pub fn intersect_many(
        sets: &[&Self],
        out: &mut Vec<u32>,
        scratch_a: &mut Vec<u32>,
        words: &mut Vec<u64>,
    ) {
        out.clear();
        if sets.is_empty() {
            return;
        }
        if sets.len() == 1 {
            sets[0].push_all(out);
            return;
        }
        // Start from the two smallest sets (EmptyHeaded cardinality ordering).
        let mut order: Vec<usize> = (0..sets.len()).collect();
        order.sort_unstable_by_key(|&i| sets[i].len());
        if sets[order[0]].is_empty() {
            return;
        }
        sets[order[0]].intersect(sets[order[1]], out, words);
        for &idx in &order[2..] {
            if out.is_empty() {
                return;
            }
            scratch_a.clear();
            if let Some(b) = sets[idx].as_slice() {
                tir_adt::simd::intersect_sorted(out, b, scratch_a);
            } else {
                for &v in out.iter() {
                    if sets[idx].contains(v) {
                        scratch_a.push(v);
                    }
                }
            }
            std::mem::swap(out, scratch_a);
        }
    }
}

#[inline]
fn extract_bits(mut word: u64, base: u32, out: &mut Vec<u32>) {
    while word != 0 {
        let tz = word.trailing_zeros();
        out.push(base + tz);
        word &= word - 1;
    }
}

/// One column level of a [`ColumnarTrie`].
#[derive(Clone, Debug, Default)]
pub struct TrieLevel {
    sets: Vec<SetRepr>,
    child_base: Vec<u32>,
}

impl TrieLevel {
    /// Returns the child set for `node_idx` at this level.
    #[inline]
    pub fn set(&self, node_idx: usize) -> &SetRepr {
        &self.sets[node_idx]
    }

    /// Steps from `node_idx` on value `v` to the next level's node index (or leaf index).
    #[inline]
    pub fn step(&self, node_idx: usize, v: u32) -> Option<usize> {
        let pos = self.sets[node_idx].position(v)?;
        Some(self.child_base[node_idx] as usize + pos)
    }
}

/// EmptyHeaded multi-level columnar trie over a chosen column permutation `order`.
///
/// Each level stores hybrid [`SetRepr`] child sets; leaves map to the [`RowId`]s
/// matching that full tuple.
#[derive(Clone, Debug, Default)]
pub struct ColumnarTrie {
    order: Vec<usize>,
    levels: Vec<TrieLevel>,
    leaf_rows: Vec<RowId>,
    leaf_offsets: Vec<u32>,
}

impl ColumnarTrie {
    /// Builds a `ColumnarTrie` over `columns` ordered by `order` for the given `live_rows`.
    pub fn build(columns: &[&[u32]], order: Vec<usize>, live_rows: &[RowId]) -> Self {
        let depth = order.len();
        if depth == 0 || live_rows.is_empty() {
            return Self {
                order,
                levels: Vec::new(),
                leaf_rows: live_rows.to_vec(),
                leaf_offsets: if live_rows.is_empty() {
                    Vec::new()
                } else {
                    vec![0, live_rows.len() as u32]
                },
            };
        }

        // Pack keys inline for common arities (1..=4) to avoid indirect column lookups during sort.
        let sorted: Vec<RowId> = match order.as_slice() {
            [c0] => {
                let col0 = columns[*c0];
                let mut buf: Vec<(u32, RowId)> =
                    live_rows.iter().map(|&r| (col0[r.0 as usize], r)).collect();
                buf.sort_unstable_by_key(|&(k0, r)| (k0, r.0));
                buf.into_iter().map(|(_, r)| r).collect()
            }
            [c0, c1] => {
                let (col0, col1) = (columns[*c0], columns[*c1]);
                let mut buf: Vec<(u32, u32, RowId)> = live_rows
                    .iter()
                    .map(|&r| {
                        let i = r.0 as usize;
                        (col0[i], col1[i], r)
                    })
                    .collect();
                buf.sort_unstable_by_key(|&(k0, k1, r)| (k0, k1, r.0));
                buf.into_iter().map(|(_, _, r)| r).collect()
            }
            [c0, c1, c2] => {
                let (col0, col1, col2) = (columns[*c0], columns[*c1], columns[*c2]);
                let mut buf: Vec<([u32; 3], RowId)> = live_rows
                    .iter()
                    .map(|&r| {
                        let i = r.0 as usize;
                        ([col0[i], col1[i], col2[i]], r)
                    })
                    .collect();
                buf.sort_unstable_by_key(|&(k, r)| (k, r.0));
                buf.into_iter().map(|(_, r)| r).collect()
            }
            [c0, c1, c2, c3] => {
                let (col0, col1, col2, col3) =
                    (columns[*c0], columns[*c1], columns[*c2], columns[*c3]);
                let mut buf: Vec<([u32; 4], RowId)> = live_rows
                    .iter()
                    .map(|&r| {
                        let i = r.0 as usize;
                        ([col0[i], col1[i], col2[i], col3[i]], r)
                    })
                    .collect();
                buf.sort_unstable_by_key(|&(k, r)| (k, r.0));
                buf.into_iter().map(|(_, r)| r).collect()
            }
            _ => {
                let mut buf = live_rows.to_vec();
                buf.sort_unstable_by(|&a, &b| {
                    let ai = a.0 as usize;
                    let bi = b.0 as usize;
                    for &col in &order {
                        let ord = columns[col][ai].cmp(&columns[col][bi]);
                        if ord != std::cmp::Ordering::Equal {
                            return ord;
                        }
                    }
                    a.0.cmp(&b.0)
                });
                buf
            }
        };

        let mut levels = Vec::with_capacity(depth);
        // Active ranges in `sorted` representing parent nodes of the current level.
        let mut ranges: Vec<(usize, usize)> = vec![(0, sorted.len())];
        let mut next_ranges: Vec<(usize, usize)> = Vec::new();
        let mut distinct_vals: Vec<u32> = Vec::new();

        for &col_idx in &order {
            let col = columns[col_idx];
            let mut sets = Vec::with_capacity(ranges.len());
            let mut child_base = Vec::with_capacity(ranges.len());
            next_ranges.clear();

            for &(start, end) in &ranges {
                child_base.push(next_ranges.len() as u32);
                distinct_vals.clear();
                let mut cur = start;
                while cur < end {
                    let v = col[sorted[cur].0 as usize];
                    let run_start = cur;
                    cur += 1;
                    while cur < end && col[sorted[cur].0 as usize] == v {
                        cur += 1;
                    }
                    distinct_vals.push(v);
                    next_ranges.push((run_start, cur));
                }
                sets.push(SetRepr::from_sorted_unique(&distinct_vals));
            }

            levels.push(TrieLevel { sets, child_base });
            std::mem::swap(&mut ranges, &mut next_ranges);
        }

        let mut leaf_offsets = Vec::with_capacity(ranges.len() + 1);
        for &(start, _) in &ranges {
            leaf_offsets.push(start as u32);
        }
        leaf_offsets.push(sorted.len() as u32);

        Self {
            order,
            levels,
            leaf_rows: sorted,
            leaf_offsets,
        }
    }

    /// Column permutation indexed by this trie.
    #[inline]
    pub fn order(&self) -> &[usize] {
        &self.order
    }

    /// Depth (number of indexed columns).
    #[inline]
    pub fn depth(&self) -> usize {
        self.levels.len()
    }

    /// Returns `true` if no rows are stored in this trie.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.leaf_rows.is_empty()
    }

    /// Returns level `depth_idx`.
    #[inline]
    pub fn level(&self, depth_idx: usize) -> &TrieLevel {
        &self.levels[depth_idx]
    }

    /// Returns the root [`SetRepr`] (level 0, node 0), or `None` if empty.
    #[inline]
    pub fn root_set(&self) -> Option<&SetRepr> {
        self.levels.first().and_then(|l| l.sets.first())
    }

    /// Returns the [`RowId`] slice stored at leaf index `leaf_idx`.
    #[inline]
    pub fn leaf_rows(&self, leaf_idx: usize) -> &[RowId] {
        let start = self.leaf_offsets[leaf_idx] as usize;
        let end = self.leaf_offsets[leaf_idx + 1] as usize;
        &self.leaf_rows[start..end]
    }

    /// Exact tuple lookup following `order`, returning matching [`RowId`]s.
    pub fn lookup(&self, ordered_tuple: &[u32]) -> &[RowId] {
        if ordered_tuple.len() != self.levels.len() || self.leaf_offsets.len() < 2 {
            return &self.leaf_rows[0..0];
        }
        if self.levels.is_empty() {
            return self.leaf_rows(0);
        }
        let mut node = 0usize;
        let mut lvl = 0usize;
        let mut found = true;
        while lvl < ordered_tuple.len() && found {
            let v = ordered_tuple[lvl];
            match self.levels[lvl].step(node, v) {
                Some(next) => {
                    node = next;
                    lvl += 1;
                }
                None => {
                    found = false;
                }
            }
        }
        if found {
            self.leaf_rows(node)
        } else {
            &self.leaf_rows[0..0]
        }
    }
}
