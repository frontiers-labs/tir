use super::database::{Row, RowIds, Rows};
use super::table::Table;
use super::{Database, Error, SortId, TableId, TableSchema, Value};

/// A speculative snapshot forked from [`Color::BASE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Color(u32);

impl Color {
    pub const BASE: Color = Color(0);
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Default)]
pub(crate) struct Colors {
    pub(crate) forks: Vec<Option<(u64, Box<Database>)>>,
    free: Vec<u32>,
    next_gen: u64,
}

impl Colors {
    pub(crate) fn contains(&self, color: Color) -> bool {
        color == Color::BASE || self.forks.get(color.index()).is_some_and(Option::is_some)
    }

    pub(crate) fn reset_table(&mut self, id: TableId, schema: &TableSchema) {
        for (_, db) in self.forks.iter_mut().flatten() {
            if id.index() < db.tables.len() {
                db.tables[id.index()] = Table::new(schema.clone());
                for (t, at) in &mut db.indexes {
                    if *t == id {
                        *at = usize::MAX;
                    }
                }
                db.pending.retain(|(t, _)| *t != id);
                db.predicted.retain(|(t, _), _| *t != id);
            }
        }
    }
}

impl Database {
    /// Fork a new speculative color snapshot over [`Color::BASE`].
    pub fn color(&mut self) -> Color {
        if self.colors.forks.is_empty() {
            self.colors.forks.push(None);
        }
        self.colors.next_gen += 1;
        let fork = (self.colors.next_gen, Box::new(self.clone_inner(false)));
        let id = if let Some(id) = self.colors.free.pop() {
            self.colors.forks[id as usize] = Some(fork);
            id
        } else {
            let id = u32::try_from(self.colors.forks.len()).expect("colors fit in u32");
            self.colors.forks.push(Some(fork));
            id
        };
        Color(id)
    }

    /// Drop `color` and all of its speculative state.
    pub fn drop_color(&mut self, color: Color) {
        assert_ne!(color, Color::BASE, "the base is no color to drop");
        if self
            .colors
            .forks
            .get_mut(color.index())
            .and_then(Option::take)
            .is_none()
        {
            return;
        }
        self.locals.forget_color(color);
        if self.colors.forks.iter().all(Option::is_none) {
            self.colors.forks.clear();
            self.colors.free.clear();
        } else {
            self.colors.free.push(color.0);
        }
    }

    pub(crate) fn color_db(&self, color: Color) -> Option<&Database> {
        if color == Color::BASE {
            Some(self)
        } else {
            self.colors
                .forks
                .get(color.index())?
                .as_ref()
                .map(|(_, db)| db.as_ref())
        }
    }

    // Synchronize schemas, primitives, indexes, and invocation context added since `color` forked.
    pub(crate) fn sync_color(&mut self, color: Color) -> Result<(&mut Database, u64), Error> {
        let Some((generation, dst)) = self
            .colors
            .forks
            .get_mut(color.index())
            .and_then(Option::as_mut)
        else {
            return Err(Error::Unsupported("cannot run in a dropped color".into()));
        };
        for (i, s) in self.sorts.iter().enumerate().skip(dst.sorts.len()) {
            dst.sort_names.insert(s.name.clone(), SortId::new(i));
            dst.sorts.push(s.clone());
        }
        dst.prims.clone_from(&self.prims);
        for (i, t) in self.tables.iter().enumerate().skip(dst.tables.len()) {
            if !self.locals.contains(TableId::new(i)) {
                dst.table_names
                    .insert(t.schema.name.clone(), TableId::new(i));
            }
            dst.tables.push(Table::new(t.schema.clone()));
        }
        if dst.indexes.len() < self.indexes.len() {
            dst.indexes
                .resize(self.indexes.len(), (TableId::new(0), usize::MAX));
        }
        for (i, &(tid, at)) in self.indexes.iter().enumerate() {
            if at == usize::MAX {
                dst.indexes[i] = (tid, usize::MAX);
                continue;
            }
            let src = &self.tables[tid.index()].indexes[at];
            let valid = dst.indexes[i].0 == tid
                && dst.tables[tid.index()]
                    .indexes
                    .get(dst.indexes[i].1)
                    .is_some_and(|x| x.order == src.order && x.key_len == src.key_len);
            if !valid {
                let dst_at = dst.tables[tid.index()].ensure_index(&src.order, src.key_len);
                dst.indexes[i] = (tid, dst_at);
            }
        }
        dst.active_invocation = self.active_invocation.clone();
        Ok((dst, *generation))
    }

    pub fn mark(&self) -> u32 {
        self.uf.len()
    }
    pub fn equality_revision(&self, color: Color) -> u64 {
        self.color_db(color).map_or(0, |db| db.uf.revision())
    }
    pub fn union_in(&mut self, color: Color, a: Value, b: Value) {
        if color == Color::BASE {
            self.union(a, b);
        } else if let Some((_, db)) = self
            .colors
            .forks
            .get_mut(color.index())
            .and_then(Option::as_mut)
        {
            db.union(a, b);
        }
    }
    pub fn insert_in(&mut self, color: Color, table: TableId, row: &[Value]) -> Result<(), Error> {
        if color == Color::BASE {
            self.insert(table, row)
        } else {
            self.sync_color(color)?.0.insert(table, row)
        }
    }
    pub fn remove_in(&mut self, color: Color, table: TableId, key: &[Value]) {
        if color == Color::BASE {
            self.remove(table, key);
        } else if let Ok((fork, _)) = self.sync_color(color) {
            fork.remove(table, key);
        }
    }
    pub fn find_in(&self, color: Color, value: Value) -> Value {
        self.color_db(color).map_or(value, |db| db.find(value))
    }
    pub fn lookup_in(&self, color: Color, table: TableId, key: &[Value]) -> Option<Value> {
        let db = self.color_db(color)?;
        (table.index() < db.tables.len())
            .then(|| db.lookup(table, key))
            .flatten()
    }
    pub fn rows_in(&self, color: Color, table: TableId) -> impl Iterator<Item = Row<'_>> {
        let live = self
            .color_db(color)
            .and_then(|db| db.tables.get(table.index()));
        let (t, end) = live.map_or((&self.tables[table.index()], 0), |t| (t, t.len() as u32));
        Rows {
            table: t,
            ids: RowIds::Log(0..end),
        }
    }
}
