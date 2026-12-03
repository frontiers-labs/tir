use std::num::NonZeroUsize;

use tir_adt::CacheInfo;

pub(crate) const EMPTY: u32 = u32::MAX;

pub(crate) fn l2() -> usize {
    CacheInfo::detect().l2.map_or(256 << 10, NonZeroUsize::get)
}

#[derive(Clone, Copy)]
struct Slot {
    hash: u32,
    id: u32,
}

// Open-addressing linear-probing table over ids with Knuth Algorithm R deletion.
#[derive(Clone, Default)]
pub(crate) struct RowTable {
    slots: Vec<Slot>,
    len: usize,
}

impl RowTable {
    pub(crate) fn get(&self, hash: u32, mut eq: impl FnMut(u32) -> bool) -> Option<u32> {
        Some(self.slots[self.position(hash, &mut eq)?].id)
    }

    pub(crate) fn insert(
        &mut self,
        hash: u32,
        id: u32,
        mut eq: impl FnMut(u32) -> bool,
    ) -> Option<u32> {
        if (self.len + 1) * 2 > self.slots.len() {
            let size = (self.slots.len() * 2).max(16);
            let old = std::mem::replace(&mut self.slots, vec![Slot { hash: 0, id: EMPTY }; size]);
            for slot in old.into_iter().filter(|s| s.id != EMPTY) {
                let mut at = slot.hash as usize & (size - 1);
                while self.slots[at].id != EMPTY {
                    at = (at + 1) & (size - 1);
                }
                self.slots[at] = slot;
            }
        }
        let mask = self.slots.len() - 1;
        let mut at = hash as usize & mask;
        loop {
            let slot = &mut self.slots[at];
            if slot.id == EMPTY {
                *slot = Slot { hash, id };
                self.len += 1;
                return None;
            }
            if slot.hash == hash && eq(slot.id) {
                return Some(std::mem::replace(&mut slot.id, id));
            }
            at = (at + 1) & mask;
        }
    }

    pub(crate) fn remove(&mut self, hash: u32, mut eq: impl FnMut(u32) -> bool) -> Option<u32> {
        let mut hole = self.position(hash, &mut eq)?;
        let id = self.slots[hole].id;
        let (mask, mut next) = (self.slots.len() - 1, hole);
        loop {
            next = (next + 1) & mask;
            let slot = self.slots[next];
            if slot.id == EMPTY {
                break;
            }
            if (next.wrapping_sub(slot.hash as usize) & mask) >= (next.wrapping_sub(hole) & mask) {
                self.slots[hole] = slot;
                hole = next;
            }
        }
        self.slots[hole].id = EMPTY;
        self.len -= 1;
        Some(id)
    }

    fn position(&self, hash: u32, eq: &mut impl FnMut(u32) -> bool) -> Option<usize> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut at = hash as usize & mask;
        loop {
            let slot = self.slots[at];
            if slot.id == EMPTY {
                return None;
            }
            if slot.hash == hash && eq(slot.id) {
                return Some(at);
            }
            at = (at + 1) & mask;
        }
    }
}

#[derive(Clone)]
pub(crate) enum KeyMap {
    Unit(Option<u32>),
    Table(RowTable, bool),
}

impl KeyMap {
    pub(crate) fn new(keys: usize) -> Self {
        match keys {
            0 => Self::Unit(None),
            1 => Self::Table(RowTable::default(), true),
            _ => Self::Table(RowTable::default(), false),
        }
    }

    pub(crate) fn get(&self, key: &[u32], hash: u32, cols: &[Vec<u32>]) -> Option<u32> {
        match self {
            Self::Unit(row) => *row,
            Self::Table(t, single) => t.get(hash, |r| *single || same_key(cols, r, key)),
        }
    }

    pub(crate) fn insert(&mut self, key: &[u32], hash: u32, row: u32, cols: &[Vec<u32>]) {
        match self {
            Self::Unit(slot) => *slot = Some(row),
            Self::Table(t, single) => {
                _ = t.insert(hash, row, |old| *single || same_key(cols, old, key));
            }
        }
    }

    pub(crate) fn remove(&mut self, row: u32, hash: u32) {
        match self {
            Self::Unit(slot) => *slot = None,
            Self::Table(t, _) => _ = t.remove(hash, |id| id == row),
        }
    }
}

pub(crate) fn same_key<C: AsRef<[u32]>>(columns: &[C], row: u32, key: &[u32]) -> bool {
    key.iter()
        .zip(columns)
        .all(|(&cell, column)| column.as_ref()[row as usize] == cell)
}
