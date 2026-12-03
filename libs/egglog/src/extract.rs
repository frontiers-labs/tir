// Copyright (c) 2025 egraphs-good
// SPDX-License-Identifier: MIT
// Adapted from egglog 4b5686be, src/extract.rs. See libs/egglog/LICENSE-MIT.

//! Bellman-Ford tree extraction and in-place speculative e-graph commit.

use std::collections::{HashMap, HashSet};

use tir_adt::FxBuildHasher;
use tir_adt::simd::hash_row;

use crate::core::{SortDesc, Table};
use crate::sort::{inner_values, make_container, reconstruct_base, reconstruct_container};
use crate::{
    Color, CostSpec, Database, Error, Merge, SortId, SortKind, TableId, TableKind, TermDag, TermId,
    Value,
};

type Map<K, V> = HashMap<K, V, FxBuildHasher>;
type IdSet = HashSet<u32, FxBuildHasher>;
type Materialized = (Vec<Value>, Map<u32, Value>, IdSet);

pub type DefaultCost = u64;

/// Default uniform additive cost of 1 per constructor node.
pub const DEFAULT_COST_MODEL: CostSpec = CostSpec::Additive(1);

#[derive(Clone, Copy, Debug)]
pub(crate) enum CostModel {
    Additive(u64),
    KeyedTable {
        ctor_table: TableId,
        key_col: usize,
        cost_table: TableId,
        missing_cost: u64,
    },
}

/// Bellman-Ford tree extractor over all extractable constructors of a [`Database`].
pub struct Extractor<'g> {
    db: &'g Database,
    refines: Option<TableId>,
    model: CostModel,
    tables: Vec<TableId>,
    made: HashSet<SortId, FxBuildHasher>,
    costs: Map<Value, u64>,
    parent: Map<Value, (TableId, Vec<Value>)>,
}

impl<'g> Extractor<'g> {
    pub fn new(db: &'g Database) -> Self {
        Self::build(db, None, CostModel::Additive(1))
    }

    pub fn new_in(db: &'g Database, color: Color) -> Self {
        Self::new(db.color_db(color).unwrap_or(db))
    }

    pub fn best(&self, value: Value) -> Result<(TermDag, TermId), Error> {
        let mut dag = TermDag::default();
        let term = self
            .best_term(&mut dag, value, &mut Map::default())
            .ok_or_else(|| Error::ExtractError(format!("no term for {value:?}")))?;
        Ok((dag, term))
    }

    pub(crate) fn best_terms(
        &self,
        dag: &mut TermDag,
        values: impl IntoIterator<Item = Value>,
    ) -> Map<Value, TermId> {
        let mut cache = Map::default();
        values
            .into_iter()
            .filter_map(|v| self.best_term(dag, v, &mut cache).map(|t| (v, t)))
            .collect()
    }

    fn best_term(
        &self,
        dag: &mut TermDag,
        value: Value,
        cache: &mut Map<(Value, SortId), TermId>,
    ) -> Option<TermId> {
        let class = self.db.find(value);
        let sort = *self
            .db
            .schema()
            .table(self.parent.get(&class)?.0)
            .columns()
            .last()?;
        Some(self.term(dag, class, sort, cache))
    }

    fn build(db: &'g Database, refines: Option<TableId>, model: CostModel) -> Self {
        let (mut made, mut tables) = (HashSet::default(), Vec::new());
        for (id, t) in db.schema().tables() {
            if t.kind() == TableKind::Constructor && !t.is_unextractable() {
                made.insert(*t.columns().last().expect("output"));
                if !t.name().starts_with('@') {
                    tables.push(id);
                }
            }
        }
        let mut ext = Self {
            db,
            refines,
            model,
            tables,
            made,
            costs: Map::default(),
            parent: Map::default(),
        };
        ext.bellman_ford();
        ext
    }

    fn base_cost(&self) -> u64 {
        match self.model {
            CostModel::Additive(n) => n,
            CostModel::KeyedTable { .. } => 0,
        }
    }

    fn cost(&self, value: Value, sort: SortId) -> Option<u64> {
        match self.db.sorts[sort.index()].kind {
            SortKind::Container(_) => inner_values(self.db, sort, self.db.find(value))
                .into_iter()
                .try_fold(self.base_cost(), |a, (s, v)| {
                    Some(a.saturating_add(self.cost(v, s)?))
                }),
            SortKind::Eq if self.made.contains(&sort) => {
                self.costs.get(&self.db.find(value)).copied()
            }
            _ => Some(self.base_cost()),
        }
    }

    fn row_cost(&self, table: TableId, row: &[Value]) -> Option<u64> {
        let s = self.db.schema().table(table);
        let keys = s.key_arity();
        let head = match self.model {
            CostModel::Additive(n) => s.cost().unwrap_or(n),
            CostModel::KeyedTable {
                ctor_table,
                key_col,
                cost_table,
                missing_cost,
            } if table == ctor_table && key_col < keys => {
                let key = if self.db.sorts[s.columns()[key_col].index()].kind == SortKind::Eq {
                    self.db.find(row[key_col])
                } else {
                    row[key_col]
                };
                self.db
                    .lookup(cost_table, &[key])
                    .map_or(missing_cost, |v| {
                        u64::try_from(self.db.base_value::<i64>(v)).unwrap_or(0)
                    })
            }
            CostModel::KeyedTable { .. } => s.cost().unwrap_or(1),
        };
        row[..keys]
            .iter()
            .zip(s.columns())
            .try_fold(head, |a, (&v, &sort)| {
                Some(a.saturating_add(self.cost(v, sort)?))
            })
    }

    fn has_term(&self, value: Value, sort: SortId) -> bool {
        match self.db.sorts[sort.index()].kind {
            SortKind::Container(_) => inner_values(self.db, sort, self.db.find(value))
                .iter()
                .all(|&(s, v)| self.has_term(v, s)),
            SortKind::Eq if self.made.contains(&sort) => {
                self.parent.contains_key(&self.db.find(value))
            }
            _ => true,
        }
    }

    fn bellman_ford(&mut self) {
        let snaps: Vec<(TableId, usize, Vec<Value>)> = self
            .tables
            .iter()
            .filter_map(|&table| {
                let arity = self.db.schema().table(table).columns().len();
                let data: Vec<Value> = self
                    .db
                    .rows(table)
                    .filter(|r| !r.is_subsumed())
                    .flat_map(|r| r.values())
                    .collect();
                (!data.is_empty()).then_some((table, arity, data))
            })
            .collect();
        let refines: Vec<(Value, Value)> = self
            .refines
            .into_iter()
            .flat_map(|t| {
                self.db
                    .rows(t)
                    .filter(|r| !r.is_subsumed())
                    .map(|r| (self.db.find(r[0]), self.db.find(r[1])))
            })
            .collect();
        for pass in 0..2 {
            while {
                let mut changed = false;
                for (table, arity, data) in &snaps {
                    let s = self.db.schema().table(*table);
                    for row in data.chunks_exact(*arity) {
                        let eclass = self.db.find(row[arity - 1]);
                        if pass == 0 {
                            if let Some(c) = self.row_cost(*table, row)
                                && self.costs.get(&eclass).is_none_or(|&old| c < old)
                            {
                                self.costs.insert(eclass, c);
                                changed = true;
                            }
                        } else if !self.parent.contains_key(&eclass)
                            && self.costs.get(&eclass).copied() == self.row_cost(*table, row)
                            && row[..s.key_arity()]
                                .iter()
                                .zip(s.columns())
                                .all(|(&v, &sort)| self.has_term(v, sort))
                        {
                            self.parent.insert(eclass, (*table, row.to_vec()));
                            changed = true;
                        }
                    }
                }
                for &(spec, target) in &refines {
                    if pass == 0 {
                        if let Some(&c) = self.costs.get(&target)
                            && self.costs.get(&spec).is_none_or(|&old| c < old)
                        {
                            self.costs.insert(spec, c);
                            changed = true;
                        }
                    } else if !self.parent.contains_key(&spec)
                        && self.costs.get(&spec) == self.costs.get(&target)
                        && let Some(w) = self.parent.get(&target).cloned()
                    {
                        self.parent.insert(spec, w);
                        changed = true;
                    }
                }
                changed
            } {}
        }
    }

    fn term(
        &self,
        dag: &mut TermDag,
        value: Value,
        sort: SortId,
        cache: &mut Map<(Value, SortId), TermId>,
    ) -> TermId {
        if let Some(&term) = cache.get(&(value, sort)) {
            return term;
        }
        let kind = self.db.sorts[sort.index()].kind;
        let term = if matches!(kind, SortKind::Container(_)) {
            let terms = inner_values(self.db, sort, self.db.find(value))
                .into_iter()
                .map(|(s, v)| self.term(dag, v, s, cache))
                .collect();
            reconstruct_container(self.db, sort, dag, terms)
        } else if kind == SortKind::Eq
            && let Some((table, row)) = self.parent.get(&self.db.find(value))
        {
            let s = self.db.schema().table(*table);
            let children = row[..s.key_arity()]
                .iter()
                .zip(s.columns())
                .map(|(&v, &sort)| self.term(dag, v, sort, cache))
                .collect();
            dag.app(s.name().to_owned(), children)
        } else {
            reconstruct_base(self.db, sort, value, dag)
        };
        cache.insert((value, sort), term);
        term
    }
}

fn live_rows(t: &Table) -> impl Iterator<Item = u32> + '_ {
    (0..t.len() as u32).filter(|&r| t.is_live(r))
}

/// Which root rows [`Database::commit_extracted_in`] extracts and rewrites in place.
#[derive(Clone, Debug)]
pub enum ExtractRoot {
    Table(TableId),
    Key(TableId, Vec<Value>),
}

enum ExtractedNode {
    Base(Value),
    Leaf(SortId, Value),
    Container(SortId, Vec<usize>),
    Ctor(TableId, Value, Value, Vec<usize>),
}

enum RootPlan {
    Table(TableId, usize, Vec<Vec<Value>>, Vec<Vec<usize>>),
    Key(TableId, Vec<Value>, Option<Value>, usize),
}

#[derive(Clone)]
enum CarryCell {
    Raw(Value),
    Eq(Value),
    Container(SortId, Vec<CarryCell>),
    Ctor(TableId, Vec<CarryCell>),
}

struct BaseGraph<'a> {
    db: &'a Database,
    ctors: Vec<TableId>,
    by_out: Map<u32, Vec<(TableId, u32)>>,
}

impl<'a> BaseGraph<'a> {
    fn new(db: &'a Database) -> Self {
        let ctors: Vec<TableId> = (0..db.tables.len())
            .filter(|&t| db.tables[t].schema.kind == TableKind::Constructor)
            .map(TableId::new)
            .collect();
        let mut by_out: Map<u32, Vec<(TableId, u32)>> = Map::default();
        for &tid in &ctors {
            let t = &db.tables[tid.index()];
            for r in live_rows(t) {
                by_out
                    .entry(t.cell(r, t.schema.keys))
                    .or_default()
                    .push((tid, r));
            }
        }
        Self { db, ctors, by_out }
    }

    fn push_eqs(&self, sort: SortId, value: Value, seen: &mut IdSet, stack: &mut Vec<u32>) {
        match self.db.sorts[sort.index()].kind {
            SortKind::Eq => {
                let root = self.db.find(value).raw();
                if seen.insert(root) {
                    stack.push(root);
                }
            }
            SortKind::Container(_) => {
                for (s, v) in inner_values(self.db, sort, self.db.find(value)) {
                    self.push_eqs(s, v, seen, stack);
                }
            }
            SortKind::Base(_) => {}
        }
    }

    fn close(&self, seen: &mut IdSet, stack: &mut Vec<u32>) {
        while let Some(class) = stack.pop() {
            for &(tid, row) in self.by_out.get(&class).into_iter().flatten() {
                let t = &self.db.tables[tid.index()];
                for (col, &sort) in t.schema.columns[..t.schema.keys].iter().enumerate() {
                    self.push_eqs(sort, Value::new(t.cell(row, col)), seen, stack);
                }
            }
        }
    }

    fn alive(&self, sort: SortId, value: Value, dead: &IdSet, protected: &IdSet) -> bool {
        self.reachable([(sort, value)])
            .iter()
            .all(|c| !dead.contains(c) || protected.contains(c))
    }

    fn reachable(&self, seeds: impl IntoIterator<Item = (SortId, Value)>) -> IdSet {
        let (mut seen, mut stack) = (IdSet::default(), Vec::new());
        for (s, v) in seeds {
            self.push_eqs(s, v, &mut seen, &mut stack);
        }
        self.close(&mut seen, &mut stack);
        seen
    }
}

impl Database {
    /// Extract optimal terms for `roots` from `color` under `cost` and commit
    /// the extracted DAG in place into the base, dropping `color`.
    pub fn commit_extracted_in(
        &mut self,
        color: Color,
        mark: u32,
        roots: &[ExtractRoot],
        carried: &[TableId],
        cost: CostSpec,
    ) -> Result<(), Error> {
        let model = cost.resolve(|name| self.table(name))?;
        self.commit_extracted(color, mark, roots, carried, None, model)
    }

    pub(crate) fn commit_extracted(
        &mut self,
        color: Color,
        mark: u32,
        roots: &[ExtractRoot],
        carried: &[TableId],
        refines: Option<TableId>,
        model: CostModel,
    ) -> Result<(), Error> {
        assert_ne!(color, Color::BASE, "the base is no color to commit");
        if !self.colors.contains(color) {
            return Err(Error::Unsupported("cannot commit a dropped color".into()));
        }
        if !self.pending.is_empty() || self.uf.unions() > 0 {
            self.rebuild()?;
        }
        self.sync_color(color)?.0.rebuild()?;

        let fork = self.color_db(color).expect("live color");
        let (nodes, root_plans, carried_rows, old_roots) =
            build_commit_plan(self, fork, mark, roots, carried, refines, model)?;
        let old_base = BaseGraph::new(self).reachable(old_roots);

        self.drop_color(color);
        let (values, color_to_base, new_live) = self.materialize_plan(&nodes, mark)?;
        self.apply_root_updates(&root_plans, &values)?;
        let carried_set: HashSet<TableId, FxBuildHasher> = carried.iter().copied().collect();
        let truly_dead = self.sweep_dead_rows(&old_base, &new_live, &carried_set);
        self.restore_carried(carried_rows, mark, &color_to_base, &truly_dead)?;
        self.rebuild()
    }

    fn materialize_plan(
        &mut self,
        nodes: &[ExtractedNode],
        mark: u32,
    ) -> Result<Materialized, Error> {
        let mut values = Vec::with_capacity(nodes.len());
        let (mut map, mut live) = (Map::default(), IdSet::default());
        for node in nodes {
            let v = match node {
                ExtractedNode::Base(v) => *v,
                ExtractedNode::Leaf(sort, old) => {
                    let v = if old.raw() < mark {
                        self.find(*old)
                    } else {
                        self.fresh(*sort)
                    };
                    map.insert(old.raw(), v);
                    live.insert(v.raw());
                    v
                }
                ExtractedNode::Container(sort, elems) => {
                    let data = elems.iter().map(|&i| values[i]).collect();
                    make_container(self, *sort, data).ok_or_else(|| {
                        Error::Unsupported(format!(
                            "cannot materialize container sort `{}`",
                            self.sorts[sort.index()].name
                        ))
                    })?
                }
                ExtractedNode::Ctor(table, old, origin, children) => {
                    let key: Vec<Value> = children.iter().map(|&i| values[i]).collect();
                    let v = self.entry(*table, &key)?;
                    map.insert(old.raw(), v);
                    map.insert(origin.raw(), v);
                    live.insert(v.raw());
                    v
                }
            };
            values.push(v);
        }
        Ok((values, map, live))
    }

    fn apply_root_updates(&mut self, roots: &[RootPlan], values: &[Value]) -> Result<(), Error> {
        for root in roots {
            match root {
                RootPlan::Table(table, keys, old_rows, new_rows) => {
                    let old_map: Map<&[Value], &[Value]> = old_rows
                        .iter()
                        .map(|r| (&r[..*keys], &r[*keys..]))
                        .collect();
                    let new_map: Map<Vec<Value>, Vec<Value>> = new_rows
                        .iter()
                        .map(|idxs| {
                            let row: Vec<Value> = idxs.iter().map(|&i| values[i]).collect();
                            (row[..*keys].to_vec(), row[*keys..].to_vec())
                        })
                        .collect();
                    for old in old_rows {
                        if new_map.get(&old[..*keys]).map(Vec::as_slice) != Some(&old[*keys..]) {
                            self.remove(*table, &old[..*keys]);
                        }
                    }
                    for (mut k, v) in new_map {
                        if old_map.get(k.as_slice()) != Some(&v.as_slice()) {
                            k.extend(v);
                            self.insert(*table, &k)?;
                        }
                    }
                }
                RootPlan::Key(table, key, old_out, new_out) => {
                    let v = values[*new_out];
                    if *old_out != Some(v) {
                        if old_out.is_some() {
                            self.remove(*table, key);
                        }
                        self.insert(*table, &[key.as_slice(), &[v]].concat())?;
                    }
                }
            }
        }
        Ok(())
    }

    fn sweep_dead_rows(
        &mut self,
        old_base: &IdSet,
        new_live: &IdSet,
        carried: &HashSet<TableId, FxBuildHasher>,
    ) -> IdSet {
        let dead_cands: IdSet = old_base.difference(new_live).copied().collect();
        if dead_cands.is_empty() {
            return IdSet::default();
        }
        let dead_ids = {
            let g = BaseGraph::new(self);
            let mut prot = new_live.clone();
            let mut stack: Vec<u32> = new_live.iter().copied().collect();
            for (t, table) in self.tables.iter().enumerate() {
                if table.live_len() == 0
                    || table.schema.ids.is_empty()
                    || carried.contains(&TableId::new(t))
                    || table.schema.kind == TableKind::Constructor
                {
                    continue;
                }
                for row in live_rows(table) {
                    for (col, &s) in table.schema.columns.iter().enumerate() {
                        g.push_eqs(s, Value::new(table.cell(row, col)), &mut prot, &mut stack);
                    }
                }
            }
            let carried_fns: Vec<TableId> = carried
                .iter()
                .copied()
                .filter(|&tid| {
                    let t = &self.tables[tid.index()];
                    t.live_len() > 0
                        && t.schema.kind == TableKind::Function
                        && self.sorts[t.schema.columns[t.schema.keys].index()]
                            .kind
                            .has_ids()
                })
                .collect();
            loop {
                g.close(&mut prot, &mut stack);
                let before = prot.len();
                for &tid in &carried_fns {
                    let t = &self.tables[tid.index()];
                    let k = t.schema.keys;
                    for row in live_rows(t) {
                        if t.schema.columns[..k].iter().enumerate().all(|(c, &s)| {
                            g.alive(s, Value::new(t.cell(row, c)), &dead_cands, &prot)
                        }) {
                            g.push_eqs(
                                t.schema.columns[k],
                                Value::new(t.cell(row, k)),
                                &mut prot,
                                &mut stack,
                            );
                        }
                    }
                }
                if prot.len() == before {
                    break;
                }
            }
            let mut dead_ids: IdSet = dead_cands.difference(&prot).copied().collect();
            while !dead_ids.is_empty() {
                let before = dead_ids.len();
                let dead_vec: Vec<u32> = dead_ids.iter().copied().collect();
                for cid in self.containers.holding(&dead_vec, &|id| self.uf.find(id)) {
                    if !prot.contains(&cid) {
                        dead_ids.insert(cid);
                    }
                }
                for &tid in &g.ctors {
                    let t = &self.tables[tid.index()];
                    let k = t.schema.keys;
                    for r in live_rows(t) {
                        let out = t.cell(r, k);
                        if !prot.contains(&out)
                            && t.schema
                                .ids
                                .iter()
                                .any(|&c| c < k && dead_ids.contains(&t.cell(r, c)))
                        {
                            dead_ids.insert(out);
                        }
                    }
                }
                if dead_ids.len() == before {
                    break;
                }
            }
            dead_ids
        };
        if dead_ids.is_empty() {
            return dead_ids;
        }
        for t in 0..self.tables.len() {
            let tid = TableId::new(t);
            let table = &self.tables[t];
            if (table.schema.kind != TableKind::Constructor && !carried.contains(&tid))
                || table.live_len() == 0
                || table.schema.ids.is_empty()
            {
                continue;
            }
            let k = table.schema.keys;
            let doomed: Vec<(u32, u32)> = live_rows(table)
                .filter(|&r| {
                    table
                        .schema
                        .ids
                        .iter()
                        .any(|&c| dead_ids.contains(&table.cell(r, c)))
                })
                .map(|r| {
                    let key: Vec<u32> = (0..k).map(|c| table.cell(r, c)).collect();
                    (r, hash_row(&key))
                })
                .collect();
            if !doomed.is_empty() {
                for (r, h) in doomed {
                    self.remove_row(tid, r, h);
                }
                self.tables[t].maybe_compact();
            }
        }
        dead_ids
    }

    fn restore_carried(
        &mut self,
        rows: Vec<(TableId, Vec<CarryCell>)>,
        mark: u32,
        map: &Map<u32, Value>,
        dead: &IdSet,
    ) -> Result<(), Error> {
        for (table, cells) in rows {
            let Some(row) = cells
                .into_iter()
                .map(|c| self.resolve_carry_cell(c, mark, map, dead))
                .collect::<Option<Vec<Value>>>()
            else {
                continue;
            };
            let s = self.schema().table(table);
            let eager = matches!(
                s.merge(),
                Some(Merge::Prim(..) | Merge::Const(_) | Merge::Function(..))
            );
            if s.kind() == TableKind::Function
                && !eager
                && self.lookup(table, &row[..s.key_arity()]) == Some(row[s.key_arity()])
            {
                continue;
            }
            self.insert(table, &row)?;
        }
        Ok(())
    }

    fn resolve_carry_cell(
        &mut self,
        cell: CarryCell,
        mark: u32,
        map: &Map<u32, Value>,
        dead: &IdSet,
    ) -> Option<Value> {
        match cell {
            CarryCell::Raw(v) => Some(v),
            CarryCell::Eq(c) => map
                .get(&c.raw())
                .copied()
                .or_else(|| (c.raw() < mark && !dead.contains(&c.raw())).then(|| self.find(c))),
            CarryCell::Container(sort, elems) => {
                let data = elems
                    .into_iter()
                    .map(|e| self.resolve_carry_cell(e, mark, map, dead))
                    .collect::<Option<_>>()?;
                make_container(self, sort, data)
            }
            CarryCell::Ctor(table, children) => {
                let key: Vec<Value> = children
                    .into_iter()
                    .map(|e| self.resolve_carry_cell(e, mark, map, dead))
                    .collect::<Option<_>>()?;
                self.entry(table, &key).ok()
            }
        }
    }
}

#[allow(clippy::type_complexity)]
fn build_commit_plan(
    base: &Database,
    fork: &Database,
    mark: u32,
    roots: &[ExtractRoot],
    carried: &[TableId],
    refines: Option<TableId>,
    model: CostModel,
) -> Result<
    (
        Vec<ExtractedNode>,
        Vec<RootPlan>,
        Vec<(TableId, Vec<CarryCell>)>,
        Vec<(SortId, Value)>,
    ),
    Error,
> {
    let ext = Extractor::build(fork, refines, model);
    let (mut nodes, mut memo) = (Vec::new(), Map::default());
    let (mut root_plans, mut old_roots) = (Vec::with_capacity(roots.len()), Vec::new());
    for root in roots {
        match root {
            ExtractRoot::Table(table) => {
                let s = base.schema().table(*table);
                if s.kind() == TableKind::Constructor {
                    return Err(Error::Unsupported(format!(
                        "cannot use constructor `{}` as an extraction root",
                        s.name()
                    )));
                }
                let cols = s.columns();
                let old_rows: Vec<Vec<Value>> = base
                    .rows(*table)
                    .map(|r| {
                        let cells: Vec<Value> = r.values().collect();
                        old_roots.extend(cols.iter().copied().zip(cells.iter().copied()));
                        cells
                    })
                    .collect();
                let new_rows = fork
                    .rows(*table)
                    .map(|r| {
                        r.values()
                            .zip(cols)
                            .map(|(c, &sort)| plan_value(&ext, c, sort, &mut nodes, &mut memo))
                            .collect()
                    })
                    .collect::<Result<_, _>>()?;
                root_plans.push(RootPlan::Table(*table, s.key_arity(), old_rows, new_rows));
            }
            ExtractRoot::Key(table, key) => {
                let s = base.schema().table(*table);
                if s.kind() != TableKind::Function {
                    return Err(Error::Unsupported(format!(
                        "root key requires function table, got `{}`",
                        s.name()
                    )));
                }
                if key.len() != s.key_arity() {
                    return Err(Error::Arity {
                        table: s.name().to_owned(),
                        expected: s.key_arity(),
                        found: key.len(),
                    });
                }
                let out_sort = s.columns()[s.key_arity()];
                let old_out = base.lookup(*table, key);
                if let Some(old) = old_out {
                    old_roots.push((out_sort, old));
                }
                let color_out = fork.lookup(*table, key).ok_or_else(|| Error::Missing {
                    table: s.name().to_owned(),
                })?;
                let new_out = plan_value(&ext, color_out, out_sort, &mut nodes, &mut memo)?;
                root_plans.push(RootPlan::Key(*table, key.clone(), old_out, new_out));
            }
        }
    }
    let mut planned = IdSet::default();
    for node in &nodes {
        if let ExtractedNode::Leaf(_, o) = node {
            planned.insert(o.raw());
        } else if let ExtractedNode::Ctor(_, o, orig, _) = node {
            planned.extend([o.raw(), orig.raw()]);
        }
    }
    let carried_rows = snapshot_carried(fork, mark, carried, &planned);
    Ok((nodes, root_plans, carried_rows, old_roots))
}

fn plan_value(
    ext: &Extractor<'_>,
    value: Value,
    sort: SortId,
    nodes: &mut Vec<ExtractedNode>,
    memo: &mut Map<(Value, SortId), usize>,
) -> Result<usize, Error> {
    let key = match ext.db.sorts[sort.index()].kind {
        SortKind::Base(_) => value,
        _ => ext.db.find(value),
    };
    if let Some(&idx) = memo.get(&(key, sort)) {
        return Ok(idx);
    }
    let node = match ext.db.sorts[sort.index()].kind {
        SortKind::Container(_) => {
            if !matches!(ext.db.sorts[sort.index()].desc, SortDesc::Container { .. }) {
                return Err(Error::Unsupported(format!(
                    "cannot materialize container sort `{}`",
                    ext.db.sorts[sort.index()].name
                )));
            }
            let elems = inner_values(ext.db, sort, key)
                .into_iter()
                .map(|(s, v)| plan_value(ext, v, s, nodes, memo))
                .collect::<Result<_, _>>()?;
            ExtractedNode::Container(sort, elems)
        }
        SortKind::Eq => {
            if let Some((table, row)) = ext.parent.get(&key) {
                let s = ext.db.schema().table(*table);
                let children = row[..s.key_arity()]
                    .iter()
                    .zip(s.columns())
                    .map(|(&v, &sort)| plan_value(ext, v, sort, nodes, memo))
                    .collect::<Result<_, _>>()?;
                let origin = ext.db.find(*row.last().expect("output"));
                ExtractedNode::Ctor(*table, key, origin, children)
            } else if ext.made.contains(&sort) {
                return Err(Error::ExtractError(format!(
                    "no term for {key:?} of sort `{}`",
                    ext.db.sorts[sort.index()].name
                )));
            } else {
                ExtractedNode::Leaf(sort, key)
            }
        }
        SortKind::Base(_) => ExtractedNode::Base(key),
    };
    let idx = nodes.len();
    nodes.push(node);
    memo.insert((key, sort), idx);
    Ok(idx)
}

type CarryCtorIndex = Map<(SortId, u32), Vec<(TableId, Vec<Value>)>>;

struct CarryCtx<'a> {
    db: &'a Database,
    mark: u32,
    planned: &'a IdSet,
    by_out: Option<CarryCtorIndex>,
    memo: Map<(SortId, u32), Option<CarryCell>>,
    visiting: IdSet,
}

impl CarryCtx<'_> {
    fn index(&mut self) -> &CarryCtorIndex {
        self.by_out.get_or_insert_with(|| {
            let mut map: CarryCtorIndex = Map::default();
            for (table, s) in self.db.schema().tables() {
                if s.kind() != TableKind::Constructor || s.is_unextractable() {
                    continue;
                }
                let (k, out_s) = (s.key_arity(), s.columns()[s.key_arity()]);
                for row in self.db.rows(table).filter(|r| !r.is_subsumed()) {
                    let out = self.db.find(row[k]).raw();
                    if out >= self.mark && !self.planned.contains(&out) {
                        map.entry((out_s, out))
                            .or_default()
                            .push((table, row.values().take(k).collect()));
                    }
                }
            }
            map
        })
    }

    fn cell(&mut self, value: Value, sort: SortId) -> (Option<CarryCell>, bool) {
        match self.db.sorts[sort.index()].kind {
            SortKind::Base(_) => (Some(CarryCell::Raw(value)), false),
            SortKind::Container(_) => {
                if !matches!(self.db.sorts[sort.index()].desc, SortDesc::Container { .. }) {
                    return (None, false);
                }
                let (mut elems, mut cyc) = (Vec::new(), false);
                for (s, v) in inner_values(self.db, sort, self.db.find(value)) {
                    let (cell, c) = self.cell(v, s);
                    cyc |= c;
                    let Some(cell) = cell else {
                        return (None, cyc);
                    };
                    elems.push(cell);
                }
                (Some(CarryCell::Container(sort, elems)), false)
            }
            SortKind::Eq => {
                let canon = self.db.find(value);
                if canon.raw() < self.mark || self.planned.contains(&canon.raw()) {
                    return (Some(CarryCell::Eq(canon)), false);
                }
                if let Some(cached) = self.memo.get(&(sort, canon.raw())) {
                    return (cached.clone(), false);
                }
                if !self.visiting.insert(canon.raw()) {
                    return (None, true);
                }
                let cands = self.index().get(&(sort, canon.raw())).cloned();
                let (mut found, mut cyc) = (None, false);
                for (table, key_vals) in cands.into_iter().flatten() {
                    let cols = self.db.schema().table(table).columns().to_vec();
                    let mut children = Vec::with_capacity(key_vals.len());
                    for (v, s) in key_vals.into_iter().zip(cols) {
                        let (cell, c) = self.cell(v, s);
                        cyc |= c;
                        let Some(cell) = cell else {
                            children.clear();
                            break;
                        };
                        children.push(cell);
                    }
                    if children.len() == self.db.schema().table(table).key_arity() {
                        found = Some(CarryCell::Ctor(table, children));
                        break;
                    }
                }
                self.visiting.remove(&canon.raw());
                if found.is_some() || !cyc {
                    self.memo.insert((sort, canon.raw()), found.clone());
                }
                let out_cyc = found.is_none() && cyc;
                (found, out_cyc)
            }
        }
    }
}

fn snapshot_carried(
    db: &Database,
    mark: u32,
    carried: &[TableId],
    planned: &IdSet,
) -> Vec<(TableId, Vec<CarryCell>)> {
    let mut ctx = CarryCtx {
        db,
        mark,
        planned,
        by_out: None,
        memo: Map::default(),
        visiting: IdSet::default(),
    };
    let mut rows = Vec::new();
    for &table in carried {
        let cols = db.schema().table(table).columns().to_vec();
        for raw in db
            .rows(table)
            .map(|r| r.values().collect::<Vec<_>>())
            .collect::<Vec<_>>()
        {
            ctx.visiting.clear();
            if let Some(cells) = raw
                .into_iter()
                .zip(&cols)
                .map(|(v, &s)| ctx.cell(v, s).0)
                .collect()
            {
                rows.push((table, cells));
            }
        }
    }
    rows
}
