// Batched columnar trie interpreter for compiled TEGG programs.

use std::borrow::Cow;
use std::ops::Range;
use std::rc::Rc;

use tir_adt::simd::{hash_row, select_same};

use super::Program;
use super::code::{Action, Bind, Node, Reg, Slice, Step};
use crate::core::{Delta, RowTable, Table, UnionFind, l2, same_key};
use crate::{Database, Error, PrimCtx, TableId, Value};

struct Batch {
    consts: Rc<[Option<u32>]>,
    cols: Vec<Vec<u32>>,
    len: usize,
}

impl Batch {
    fn width(&self) -> u32 {
        (self.consts.len() + self.cols.len()) as u32
    }
    fn at(&self, reg: Reg, i: usize) -> u32 {
        match (reg as usize).checked_sub(self.consts.len()) {
            None => self.consts[reg as usize].expect("computed premise succeeded"),
            Some(at) => self.cols[at][i],
        }
    }
    fn col(&self, reg: Reg) -> Cow<'_, [u32]> {
        match (reg as usize).checked_sub(self.consts.len()) {
            None => Cow::Owned(vec![self.at(reg, 0); self.len]),
            Some(at) => Cow::Borrowed(&self.cols[at]),
        }
    }
    fn row(&self, regs: &[Reg], i: usize) -> Vec<u32> {
        regs.iter().map(|&r| self.at(r, i)).collect()
    }
    fn select(&self, sel: &[u32], added: Vec<Vec<u32>>) -> Self {
        let mut cols: Vec<Vec<u32>> = self
            .cols
            .iter()
            .map(|c| sel.iter().map(|&i| c[i as usize]).collect())
            .collect();
        cols.extend(added);
        Self {
            consts: self.consts.clone(),
            cols,
            len: sel.len(),
        }
    }
}

pub(crate) struct Writes {
    rows: Vec<(TableId, Delta)>,
    entries: Vec<RowTable>,
    unions: Vec<(u32, u32)>,
    removed: Vec<(TableId, Vec<Value>)>,
    subsumed: Vec<(TableId, Vec<u32>)>,
}

impl Writes {
    fn new(p: &Program) -> Self {
        Self {
            rows: p
                .code
                .table_arities
                .iter()
                .zip(&p.tables)
                .map(|(&a, &id)| {
                    (
                        id,
                        Delta {
                            columns: vec![Vec::new(); a],
                            subsumed: Vec::new(),
                        },
                    )
                })
                .collect(),
            entries: vec![RowTable::default(); p.tables.len()],
            unions: Vec::new(),
            removed: Vec::new(),
            subsumed: Vec::new(),
        }
    }

    fn entry(&mut self, table: (usize, &Table), key: &[u32], hash: u32, uf: &mut UnionFind) -> u32 {
        let (_, delta) = &mut self.rows[table.0];
        let entries = &mut self.entries[table.0];
        if let Some(row) = entries.get(hash, |r| same_key(&delta.columns, r, key)) {
            return delta.columns[key.len()][row as usize];
        }
        let id = table
            .1
            .schema
            .default_value()
            .map_or_else(|| uf.fresh(), Value::raw);
        let row = delta.subsumed.len() as u32;
        for (col, &cell) in delta.columns.iter_mut().zip(key.iter().chain([&id])) {
            col.push(cell);
        }
        delta.subsumed.push(false);
        entries.insert(hash, row, |_| false);
        id
    }
}

pub(crate) fn apply_all(writes: Vec<Writes>, db: &mut Database) -> Result<(), Error> {
    for w in &writes {
        for (t, k) in &w.removed {
            db.remove(*t, k);
        }
    }
    let mut deferred = Vec::new();
    for w in writes {
        for (t, mut d) in w.rows {
            if !d.subsumed.is_empty() {
                db.apply(t, &mut d)?;
            }
        }
        deferred.push((w.subsumed, w.unions));
    }
    for (subsumed, _) in &deferred {
        for (t, k) in subsumed {
            db.subsume(*t, &k.iter().copied().map(Value::new).collect::<Vec<_>>());
        }
    }
    for (_, unions) in deferred {
        for (a, b) in unions {
            db.union(Value::new(a), Value::new(b));
        }
    }
    Ok(())
}

struct Exec<'a> {
    ctx: PrimCtx<'a>,
    indexes: &'a [(TableId, usize)],
    program: &'a Program,
    last: u32,
    writes: Writes,
    l2: usize,
}

pub(crate) fn search(
    program: &Program,
    db: &mut Database,
    ruleset: usize,
    last: Option<u32>,
) -> (Writes, Result<(), Error>) {
    for &idx in &program.used[ruleset] {
        let (t, at) = db.indexes[idx.index()];
        db.tables[t.index()].refresh_for_search(at);
    }
    let decl = &program.code.rulesets[ruleset];
    let consts: Rc<[Option<u32>]> = program.consts[ruleset]
        .iter()
        .enumerate()
        .map(|(r, v)| {
            v.map(|v| {
                if decl.id_consts.contains(&(r as u32)) {
                    db.find(v).raw()
                } else {
                    v.raw()
                }
            })
        })
        .collect();
    let root = Batch {
        consts,
        cols: Vec::new(),
        len: 1,
    };
    let (ctx, indexes) = db.parts();
    let mut exec = Exec {
        ctx,
        indexes,
        program,
        last: last.unwrap_or(0),
        writes: Writes::new(program),
        l2: l2(),
    };
    let roots = if last.is_none_or(|t| t == 0) && !decl.first.is_empty() {
        &decl.first
    } else {
        &decl.roots
    };
    let mut result = roots.iter().try_for_each(|&node| exec.node(node, &root));
    if result.is_ok() && exec.ctx.panicked.get() {
        result = Err(Error::Panic("a primitive panicked".into()));
    }
    (exec.writes, result)
}

fn visible(table: &Table, row: u32, slice: Slice, last: u32) -> bool {
    match slice {
        Slice::Any => true,
        Slice::All => !table.is_subsumed(row),
        Slice::New => !table.is_subsumed(row) && table.timestamp(row) >= last,
        Slice::Old => !table.is_subsumed(row) && table.timestamp(row) < last,
    }
}

fn index_ranges(table: &Table, at: usize, key: &[Reg], input: &Batch) -> Vec<Range<u32>> {
    let held: Vec<Cow<'_, [u32]>> = key.iter().map(|&r| input.col(r)).collect();
    let cols: Vec<&[u32]> = held.iter().map(|c| &**c).collect();
    let mut ranges = vec![0..0; input.len];
    table.indexes[at].ranges(&cols, &mut ranges);
    ranges
}

impl<'a> Exec<'a> {
    fn table(&self, t: u32) -> (&'a Table, TableId) {
        let id = self.program.tables[t as usize];
        (&self.ctx.tables[id.index()], id)
    }
    fn index(&self, i: u32) -> (&'a Table, usize) {
        let (t, at) = self.indexes[self.program.indexes[i as usize].index()];
        (&self.ctx.tables[t.index()], at)
    }
    fn batch_len(&self, bytes: usize) -> usize {
        (self.l2 / 4 / bytes).max(1)
    }

    fn node(&mut self, id: u32, input: &Batch) -> Result<(), Error> {
        if self.ctx.stop.get() {
            return Ok(());
        }
        let node: &'a Node = &self.program.code.nodes[id as usize];
        let n = input.len;
        let (mut sel, mut added) = (Vec::new(), Vec::new());
        match &node.step {
            Step::Scan(table, slice, cols) => {
                let t = self.table(*table).0;
                let all: Vec<usize> = (0..cols.len()).collect();
                let start = t.since(self.last).start as usize;
                let rows = match slice {
                    Slice::New => start..t.len(),
                    Slice::Old => 0..start,
                    Slice::All | Slice::Any => 0..t.len(),
                };
                let size = self.batch_len(4 * (cols.len() + 1));
                let mut live = Vec::new();
                for at in rows.clone().step_by(size) {
                    live.clear();
                    live.extend(
                        (at as u32..(at + size).min(rows.end) as u32).filter(|&r| t.is_live(r)),
                    );
                    if !live.is_empty() {
                        self.emit(
                            node,
                            t,
                            &all,
                            cols,
                            *slice,
                            input,
                            (0..n).map(|i| (i, live.as_slice())),
                        )?;
                    }
                }
                return Ok(());
            }
            Step::Expand(index, key, outs, slice) => {
                let (table, at) = self.index(*index);
                let idx = &table.indexes[at];
                let key_cols = &idx.order[..idx.key_len];
                let cols: Vec<usize> = (0..table.columns.len())
                    .filter(|c| !key_cols.contains(c))
                    .collect();
                if idx.is_grouped() {
                    let keys = input.col(key[0]);
                    let found = (0..n).map(|i| (i, idx.group_rows(keys[i]).expect("grouped")));
                    return self.emit(node, table, &cols, outs, *slice, input, found);
                }
                let ranges = index_ranges(table, at, key, input);
                let rows = idx.rows();
                let found = ranges
                    .iter()
                    .enumerate()
                    .map(|(i, r)| (i, &rows[r.start as usize..r.end as usize]));
                return self.emit(node, table, &cols, outs, *slice, input, found);
            }
            Step::Lookup(table, key, out, slice) => {
                let t = self.table(*table).0;
                let (keys, mut found, mut cells) =
                    (t.schema.keys, Vec::new(), Vec::with_capacity(key.len()));
                for i in 0..n {
                    cells.clear();
                    cells.extend(key.iter().map(|&r| input.at(r, i)));
                    if let Some(r) = t
                        .find(&cells, hash_row(&cells))
                        .filter(|&r| visible(t, r, *slice, self.last))
                    {
                        let val = t.columns.get(keys).map_or(0, |c| c[r as usize]);
                        match out {
                            Some(Bind::New) => found.push(val),
                            Some(Bind::Same(reg)) if val != input.at(*reg, i) => continue,
                            _ => {}
                        }
                        sel.push(i as u32);
                    } else if *slice == Slice::Any {
                        return Err(Error::Panic(format!(
                            "`{}` has no row for the key",
                            t.schema.name
                        )));
                    }
                }
                if matches!(out, Some(Bind::New)) {
                    added.push(found);
                }
            }
            Step::Check(index, key, held) => {
                let (table, at) = self.index(*index);
                if table.indexes[at].is_grouped() {
                    let (keys, idx) = (input.col(key[0]), &table.indexes[at]);
                    sel.extend((0..n as u32).filter(|&i| {
                        !idx.group_rows(keys[i as usize])
                            .is_none_or(<[u32]>::is_empty)
                            == *held
                    }));
                } else {
                    let ranges = index_ranges(table, at, key, input);
                    sel.extend((0..n as u32).filter(|&i| ranges[i as usize].is_empty() != *held));
                }
            }
            &Step::Same(a, b) => {
                if [a, b]
                    .iter()
                    .any(|&r| input.consts.get(r as usize).is_some_and(Option::is_none))
                {
                    return Ok(());
                }
                select_same(&input.col(a)[..n], &input.col(b)[..n], &mut sel);
            }
            Step::Prim(prim, args, out) => {
                let prim = self.program.externs[*prim as usize];
                let (mut found, mut vals) = (Vec::new(), Vec::with_capacity(args.len()));
                for i in 0..n {
                    vals.clear();
                    vals.extend(args.iter().map(|&r| Value::new(input.at(r, i))));
                    let Some(v) = self.ctx.call(prim, &vals) else {
                        if self.ctx.stop.get() {
                            return Ok(());
                        }
                        continue;
                    };
                    match *out {
                        Bind::New => found.push(v.raw()),
                        Bind::Same(r) if v.raw() != input.at(r, i) => continue,
                        Bind::Same(_) => {}
                    }
                    sel.push(i as u32);
                }
                if matches!(out, Bind::New) {
                    added.push(found);
                }
            }
        }
        self.finish(node, input.select(&sel, added))
    }

    #[expect(clippy::too_many_arguments, reason = "columnar row emission")]
    fn emit<'r>(
        &mut self,
        node: &'a Node,
        table: &'a Table,
        cols: &[usize],
        binds: &[Bind],
        slice: Slice,
        input: &Batch,
        found: impl Iterator<Item = (usize, &'r [u32])>,
    ) -> Result<(), Error> {
        let width = input.width();
        let (mut news, mut checks) = (Vec::new(), Vec::new());
        for (&c, &bind) in cols.iter().zip(binds) {
            match bind {
                Bind::New => news.push(c),
                Bind::Same(r) if r < width => checks.push((c, true, r as usize)),
                Bind::Same(r) => checks.push((c, false, news[(r - width) as usize])),
            }
        }
        let size = self.batch_len(4 * (input.cols.len() + news.len() + 1));
        let (mut sel, mut added) = (Vec::new(), vec![Vec::new(); news.len()]);
        for (i, rows) in found {
            for &row in rows {
                if !visible(table, row, slice, self.last)
                    || !checks.iter().all(|&(c, is_reg, src)| {
                        table.cell(row, c)
                            == if is_reg {
                                input.at(src as Reg, i)
                            } else {
                                table.cell(row, src)
                            }
                    })
                {
                    continue;
                }
                sel.push(i as u32);
                for (col, &c) in added.iter_mut().zip(&news) {
                    col.push(table.cell(row, c));
                }
                if sel.len() == size {
                    let next = std::mem::replace(&mut added, vec![Vec::new(); news.len()]);
                    self.finish(node, input.select(&sel, next))?;
                    sel.clear();
                }
            }
        }
        self.finish(node, input.select(&sel, added))
    }

    fn finish(&mut self, node: &'a Node, mut batch: Batch) -> Result<(), Error> {
        if batch.len == 0 || self.ctx.stop.get() {
            return Ok(());
        }
        for a in &node.actions {
            self.action(a, &mut batch)?;
        }
        for &c in &node.children {
            self.node(c, &batch)?;
        }
        Ok(())
    }

    fn action(&mut self, action: &'a Action, batch: &mut Batch) -> Result<(), Error> {
        let n = batch.len;
        match action {
            Action::Entry(table, args) => {
                let t = self.table(*table).0;
                let (mut out, mut key) = (Vec::with_capacity(n), Vec::with_capacity(args.len()));
                for i in 0..n {
                    key.clear();
                    key.extend(args.iter().map(|&r| batch.at(r, i)));
                    let h = hash_row(&key);
                    out.push(t.find(&key, h).map_or_else(
                        || {
                            self.writes
                                .entry((*table as usize, t), &key, h, self.ctx.uf)
                        },
                        |r| t.cell(r, args.len()),
                    ));
                }
                batch.cols.push(out);
            }
            Action::Set(table, args) => {
                let (_, delta) = &mut self.writes.rows[*table as usize];
                for (col, &r) in delta.columns.iter_mut().zip(args) {
                    col.extend_from_slice(&batch.col(r));
                }
                delta.subsumed.resize(delta.subsumed.len() + n, false);
            }
            &Action::Union(a, b) => {
                let (a, b) = (batch.col(a), batch.col(b));
                self.writes.unions.extend(
                    a.iter()
                        .zip(b.iter())
                        .filter(|(x, y)| x != y)
                        .map(|(&x, &y)| (x, y)),
                );
            }
            Action::Delete(table, args) => {
                let (t, id) = self.table(*table);
                for i in 0..n {
                    let key = batch.row(args, i);
                    if t.find(&key, hash_row(&key)).is_some() {
                        self.writes
                            .removed
                            .push((id, key.into_iter().map(Value::new).collect()));
                    }
                }
            }
            Action::Subsume(table, args) => {
                let id = self.table(*table).1;
                self.writes
                    .subsumed
                    .extend((0..n).map(|i| (id, batch.row(args, i))));
            }
            Action::Call(prim, args) => {
                let prim = self.program.externs[*prim as usize];
                let mut vals = Vec::with_capacity(args.len());
                for i in 0..n {
                    vals.clear();
                    vals.extend(args.iter().map(|&r| Value::new(batch.at(r, i))));
                    if self.ctx.call(prim, &vals).is_none() {
                        let name = &self.ctx.prims[prim.index()].name;
                        return Err(Error::Panic(format!("`{name}` has no result")));
                    }
                }
            }
            Action::Panic(msg) => return Err(Error::Panic(msg.clone())),
        }
        Ok(())
    }
}
