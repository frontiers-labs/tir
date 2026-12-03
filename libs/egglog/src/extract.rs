// Copyright (c) 2025 egraphs-good
// SPDX-License-Identifier: MIT
// Adapted from egglog 4b5686be, src/extract.rs. See libs/egglog/LICENSE-MIT.

//! Extraction of the cheapest term of an e-class, over a [`Database`].
//!
//! A [`TreeCostModel`] gives each row a cost from those of its children; a
//! [`DagCostModel`] gives marginal costs that [`TreeCostModelFromDag`]
//! adds up. Constructors marked unextractable are skipped, and a `:cost`
//! replaces the cost of one row of its constructor in the default model. An
//! e-class of a sort that no constructor makes is a leaf, printed `Sort#id`.

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

use tir_adt::FxBuildHasher;
use tir_adt::simd::hash_row;

use crate::ast::Expr;
use crate::sort::{BigInt, BigRat};
use crate::{
    ArcSort, Color, CommandOutput, Database, EGraph, Enode, Error, Merge, SortId, SortKind, Span,
    TableId, TableKind, TableSchema, TermDag, TermId, Value,
};

type Map<K, V> = HashMap<K, V, FxBuildHasher>;
// The key terms of rows, their output terms if asked for, and their dag.
type RowTerms = (Vec<TermId>, Option<Vec<TermId>>, TermDag);

/// A value that ranks extraction candidates.
pub trait Cost: Clone + Ord {}

impl<T: Clone + Ord> Cost for T {}

/// A cost with an identity and an associative, commutative, monotone
/// combination.
pub trait MonoidCost: Cost {
    fn identity() -> Self;
    fn combine(self, other: &Self) -> Self;
}

macro_rules! monoid_unsigned_cost {
    ($($cost:ty),*) => {$(
        impl MonoidCost for $cost {
            fn identity() -> Self {
                0
            }

            fn combine(self, other: &Self) -> Self {
                self.saturating_add(*other)
            }
        }
    )*};
}

monoid_unsigned_cost!(u8, u16, u32, u64, u128, usize);

impl MonoidCost for BigInt {
    fn identity() -> Self {
        Self::new(0)
    }

    fn combine(self, other: &Self) -> Self {
        &self + other
    }
}

impl MonoidCost for BigRat {
    fn identity() -> Self {
        Self::new(BigInt::new(0), BigInt::new(1)).expect("a nonzero denominator")
    }

    fn combine(self, other: &Self) -> Self {
        &self + other
    }
}

/// Marginal costs, for extraction that charges shared children once. The
/// costs leave out those of the children.
pub trait DagCostModel<C: MonoidCost> {
    fn base_value_cost(&self, db: &Database, sort: &ArcSort, value: Value) -> C;
    fn enode_cost(&self, db: &Database, func: &TableSchema, enode: &Enode<'_>) -> C;

    fn container_cost(&self, db: &Database, sort: &ArcSort, value: Value) -> C {
        let _ = (db, sort, value);
        C::identity()
    }
}

/// The cost of a tree from a note on its root and the costs of its children.
/// It must be deterministic, and a cheaper child must never make its parent
/// dearer.
pub trait TreeCostModel<C: Cost> {
    type EnodeCost;
    type ContainerCost;

    fn base_value_cost(&self, db: &Database, sort: &ArcSort, value: Value) -> C;
    fn enode_cost(&self, db: &Database, func: &TableSchema, enode: &Enode<'_>) -> Self::EnodeCost;
    fn container_cost(&self, db: &Database, sort: &ArcSort, value: Value) -> Self::ContainerCost;
    fn fold_enode_cost(&self, enode_cost: Self::EnodeCost, child_costs: &[C]) -> C;
    fn fold_container_cost(&self, container_cost: Self::ContainerCost, element_costs: &[C]) -> C;
}

// A tree cost model with its two stages fused.
trait TotalCost<C> {
    fn base(&self, db: &Database, sort: &ArcSort, value: Value) -> C;
    fn enode(&self, db: &Database, func: &TableSchema, enode: &Enode<'_>, children: &[C]) -> C;
    fn container(&self, db: &Database, sort: &ArcSort, value: Value, elements: &[C]) -> C;
}

impl<C: Cost, M: TreeCostModel<C>> TotalCost<C> for M {
    fn base(&self, db: &Database, sort: &ArcSort, value: Value) -> C {
        self.base_value_cost(db, sort, value)
    }

    fn enode(&self, db: &Database, func: &TableSchema, enode: &Enode<'_>, children: &[C]) -> C {
        self.fold_enode_cost(self.enode_cost(db, func, enode), children)
    }

    fn container(&self, db: &Database, sort: &ArcSort, value: Value, elements: &[C]) -> C {
        self.fold_container_cost(self.container_cost(db, sort, value), elements)
    }
}

/// A [`DagCostModel`] as a tree model: each cost combined with its children's.
#[derive(Clone, Debug)]
pub struct TreeCostModelFromDag<M>(pub M);

impl<C: MonoidCost, M: DagCostModel<C>> TreeCostModel<C> for TreeCostModelFromDag<M> {
    type EnodeCost = C;
    type ContainerCost = C;

    fn base_value_cost(&self, db: &Database, sort: &ArcSort, value: Value) -> C {
        self.0.base_value_cost(db, sort, value)
    }

    fn enode_cost(&self, db: &Database, func: &TableSchema, enode: &Enode<'_>) -> C {
        self.0.enode_cost(db, func, enode)
    }

    fn container_cost(&self, db: &Database, sort: &ArcSort, value: Value) -> C {
        self.0.container_cost(db, sort, value)
    }

    fn fold_enode_cost(&self, enode_cost: C, child_costs: &[C]) -> C {
        child_costs
            .iter()
            .fold(enode_cost, |cost, child| cost.combine(child))
    }

    fn fold_container_cost(&self, container_cost: C, element_costs: &[C]) -> C {
        element_costs
            .iter()
            .fold(container_cost, |cost, element| cost.combine(element))
    }
}

pub type DefaultCost = u64;

/// Each row and value costs `node_cost`, or a constructor's `:cost`.
#[derive(Clone, Debug)]
pub struct AdditiveCostModel {
    pub node_cost: DefaultCost,
}

impl Default for AdditiveCostModel {
    fn default() -> Self {
        Self { node_cost: 1 }
    }
}

pub const DEFAULT_COST_MODEL: TreeCostModelFromDag<AdditiveCostModel> =
    TreeCostModelFromDag(AdditiveCostModel { node_cost: 1 });

impl DagCostModel<DefaultCost> for AdditiveCostModel {
    fn base_value_cost(&self, _: &Database, _: &ArcSort, _: Value) -> DefaultCost {
        self.node_cost
    }

    fn enode_cost(&self, _: &Database, func: &TableSchema, _: &Enode<'_>) -> DefaultCost {
        func.cost().unwrap_or(self.node_cost)
    }
}

/// Cost model pricing rows of one constructor from a keyed `Int` table.
///
/// Rows of `ctor_table` read their cost from `cost_table[enode.children[key_col]]`,
/// falling back to `missing_cost` when absent. Other constructors cost `node_cost`,
/// and base values cost `0` so immediate counts do not skew op costs.
#[derive(Clone, Debug)]
pub struct TableCostModel {
    pub ctor_table: TableId,
    pub key_col: usize,
    pub cost_table: TableId,
    pub color: Color,
    pub missing_cost: DefaultCost,
    pub node_cost: DefaultCost,
}

impl DagCostModel<DefaultCost> for TableCostModel {
    fn base_value_cost(&self, _: &Database, _: &ArcSort, _: Value) -> DefaultCost {
        0
    }

    fn enode_cost(&self, db: &Database, func: &TableSchema, enode: &Enode<'_>) -> DefaultCost {
        let ctor_schema = db.schema().table(self.ctor_table);
        if ctor_schema.name() == func.name()
            && let Some(&raw_key) = enode.children.get(self.key_col)
        {
            let key_sort = ctor_schema.columns()[self.key_col];
            let key = if db.schema().sort(key_sort).kind() == SortKind::Eq {
                db.find_in(self.color, raw_key)
            } else {
                raw_key
            };
            return db.lookup_in(self.color, self.cost_table, &[key]).map_or(
                self.missing_cost,
                |val| {
                    let cost: i64 = db.base_values().unwrap(val);
                    u64::try_from(cost).unwrap_or(0)
                },
            );
        }
        func.cost().unwrap_or(self.node_cost)
    }
}

/// One extracted root or variant: its cost and its term in the termdag of
/// the result.
#[derive(Clone, Debug)]
pub struct ExtractedTerm<C> {
    pub cost: C,
    pub term: TermId,
}

/// The best term of each root, `None` for a root with no term.
#[derive(Clone, Debug)]
pub struct ExtractedTerms<C> {
    pub termdag: TermDag,
    pub terms: Vec<Option<ExtractedTerm<C>>>,
}

/// The variants of each root.
#[derive(Clone, Debug)]
pub struct ExtractedTermVariants<C> {
    pub termdag: TermDag,
    pub variants: Vec<Vec<ExtractedTerm<C>>>,
}

/// The cheapest term of each e-class of a database (Bellman-Ford over the
/// rows of the extractable constructors). Borrowing the database keeps the
/// costs from outliving a change to it.
pub struct TreeExtractor<'g, C: Cost> {
    db: &'g Database,
    // The color whose e-classes and rows it reads.
    color: Color,
    // Optional directed refinement relation `(spec, impl)`: `spec` may extract
    // as `impl` without merging their e-classes.
    refines: Option<TableId>,
    model: Box<dyn TotalCost<C> + 'g>,
    tables: Vec<TableId>,
    // The Eq sorts some constructor makes; e-classes of others are leaves.
    made: HashSet<SortId, FxBuildHasher>,
    costs: Map<Value, C>,
    // The row each e-class extracts to.
    parent: Map<Value, (TableId, Vec<Value>)>,
}

/// An extractor with the default cost model.
pub type Extractor<'g> = TreeExtractor<'g, DefaultCost>;

impl<'g> TreeExtractor<'g, DefaultCost> {
    pub fn new(db: &'g Database) -> Self {
        Self::new_in(db, Color::BASE)
    }

    /// The cheapest terms of the e-classes of `color`, from its rows.
    pub fn new_in(db: &'g Database, color: Color) -> Self {
        Self::build(db, color, None, DEFAULT_COST_MODEL)
    }
}

impl<'g, C: Cost> TreeExtractor<'g, C> {
    pub fn with_cost_model(db: &'g Database, model: impl TreeCostModel<C> + 'g) -> Self {
        Self::with_cost_model_in(db, Color::BASE, model)
    }

    /// The cheapest terms of the e-classes of `color` under `model`.
    pub fn with_cost_model_in(
        db: &'g Database,
        color: Color,
        model: impl TreeCostModel<C> + 'g,
    ) -> Self {
        Self::build(db, color, None, model)
    }

    /// The cheapest terms of the e-classes of `color` under `model`, allowing
    /// directed extraction across `(spec, impl)` pairs in `refines`.
    pub fn with_refines_in(
        db: &'g Database,
        color: Color,
        refines: Option<TableId>,
        model: impl TreeCostModel<C> + 'g,
    ) -> Self {
        Self::build(db, color, refines, model)
    }

    /// The best term of the e-class `value`.
    pub fn best(&self, value: Value) -> Result<(TermDag, TermId), Error> {
        let mut termdag = TermDag::default();
        let term = self
            .best_term(&mut termdag, value, &mut Map::default())
            .ok_or_else(|| Error::ExtractError(format!("no term for {value:?}")))?;
        Ok((termdag, term))
    }

    /// The extracted cost of the e-class `value`, if it has a finite term.
    pub fn cost_of(&self, value: Value) -> Option<&C> {
        let class = self.db.find_in(self.color, value);
        self.costs.get(&class)
    }

    /// The chosen constructor table and operand values for `value`, if any.
    pub fn best_row(&self, value: Value) -> Option<(TableId, &[Value])> {
        let class = self.db.find_in(self.color, value);
        self.parent
            .get(&class)
            .map(|(table, row)| (*table, row.as_slice()))
    }

    pub(crate) fn best_terms(
        &self,
        termdag: &mut TermDag,
        values: impl IntoIterator<Item = Value>,
    ) -> Map<Value, TermId> {
        let mut cache = Map::default();
        values
            .into_iter()
            .filter_map(|value| {
                self.best_term(termdag, value, &mut cache)
                    .map(|term| (value, term))
            })
            .collect()
    }

    fn best_term(
        &self,
        termdag: &mut TermDag,
        value: Value,
        cache: &mut Map<(Value, SortId), TermId>,
    ) -> Option<TermId> {
        let class = self.db.find_in(self.color, value);
        let (table, _) = self.parent.get(&class)?;
        let sort = self.db.schema().table(*table).columns().last().copied()?;
        Some(self.term(termdag, class, sort, cache))
    }

    fn build(
        db: &'g Database,
        color: Color,
        refines: Option<TableId>,
        model: impl TreeCostModel<C> + 'g,
    ) -> Self {
        let schema = db.schema();
        let constructors = schema
            .tables()
            .filter(|(_, t)| t.kind() == TableKind::Constructor && !t.is_unextractable());
        let made = constructors
            .map(|(_, t)| *t.columns().last().expect("an output"))
            .collect();
        let tables = (schema.tables())
            .filter(|(_, t)| {
                t.kind() == TableKind::Constructor
                    && !t.is_unextractable()
                    && !t.name().starts_with('@')
            })
            .map(|(id, _)| id)
            .collect();
        let mut extractor = Self {
            db,
            color,
            refines,
            model: Box::new(model),
            tables,
            made,
            costs: Map::default(),
            parent: Map::default(),
        };
        extractor.bellman_ford();
        extractor
    }

    /// Like [`TreeExtractor::with_cost_model`]; the costs cover every sort,
    /// so `rootsorts` only names the ones that will be asked for.
    pub fn compute_costs_from_rootsorts(
        rootsorts: Option<Vec<ArcSort>>,
        db: &'g Database,
        model: impl TreeCostModel<C> + 'g,
    ) -> Self {
        let _ = rootsorts;
        Self::with_cost_model(db, model)
    }

    fn sort(&self, id: SortId) -> &'g ArcSort {
        self.db.schema().sort(id).arcsort()
    }

    fn container_value(&self, value: Value, sort: &ArcSort) -> Value {
        if self.color == Color::BASE {
            return value;
        }
        let canon = self.db.find_in(self.color, value);
        sort.value_type()
            .and_then(|ty| {
                self.db
                    .container_values()
                    .lookup_mapped(ty, canon, &|v| self.db.find_in(self.color, v))
            })
            .unwrap_or(canon)
    }

    // The cost of `value` of `sort`; `None` if it has no term yet.
    fn cost(&self, value: Value, sort: &ArcSort) -> Option<C> {
        if sort.is_container_sort() {
            let value = self.container_value(value, sort);
            let elements = sort.inner_values(self.db.container_values(), value);
            let costs: Option<Vec<C>> = elements.iter().map(|(s, v)| self.cost(*v, s)).collect();
            Some(self.model.container(self.db, sort, value, &costs?))
        } else if sort.is_eq_sort() && self.made.contains(&self.db.sort(sort.name()).ok()?) {
            self.costs.get(&self.db.find_in(self.color, value)).cloned()
        } else {
            Some(self.model.base(self.db, sort, value))
        }
    }

    // Fast path when `SortId` is already known (avoids string-keyed sort lookup).
    fn cost_by_id(&self, value: Value, sort_id: SortId) -> Option<C> {
        let sort = self.sort(sort_id);
        if sort.is_container_sort() {
            let value = self.container_value(value, sort);
            let elements = sort.inner_values(self.db.container_values(), value);
            let costs: Option<Vec<C>> = elements.iter().map(|(s, v)| self.cost(*v, s)).collect();
            Some(self.model.container(self.db, sort, value, &costs?))
        } else if sort.is_eq_sort() && self.made.contains(&sort_id) {
            self.costs.get(&self.db.find_in(self.color, value)).cloned()
        } else {
            Some(self.model.base(self.db, sort, value))
        }
    }

    fn row_cost(&self, table: TableId, row: &[Value], subsumed: bool) -> Option<C> {
        let mut buf = Vec::new();
        self.row_cost_with_buf(table, row, subsumed, &mut buf)
    }

    // The cost of a row, from the costs of its children, reusing `child_buf`.
    fn row_cost_with_buf(
        &self,
        table: TableId,
        row: &[Value],
        subsumed: bool,
        child_buf: &mut Vec<C>,
    ) -> Option<C> {
        let schema = self.db.schema().table(table);
        let keys = schema.key_arity();
        child_buf.clear();
        for (&value, &sort_id) in row[..keys].iter().zip(schema.columns()) {
            child_buf.push(self.cost_by_id(value, sort_id)?);
        }
        let enode = Enode {
            name: schema.name(),
            children: &row[..keys],
            eclass: row[keys],
            subsumed,
        };
        Some(self.model.enode(self.db, schema, &enode, child_buf))
    }

    fn has_term(&self, value: Value, sort: &ArcSort) -> bool {
        if sort.is_container_sort() {
            let value = self.container_value(value, sort);
            sort.inner_values(self.db.container_values(), value)
                .iter()
                .all(|(sort, value)| self.has_term(*value, sort))
        } else if sort.is_eq_sort()
            && self
                .db
                .sort(sort.name())
                .is_ok_and(|id| self.made.contains(&id))
        {
            self.parent
                .contains_key(&self.db.find_in(self.color, value))
        } else {
            true
        }
    }

    fn has_term_by_id(&self, value: Value, sort_id: SortId) -> bool {
        let sort = self.sort(sort_id);
        if sort.is_container_sort() {
            let value = self.container_value(value, sort);
            sort.inner_values(self.db.container_values(), value)
                .iter()
                .all(|(sort, value)| self.has_term(*value, sort))
        } else if sort.is_eq_sort() && self.made.contains(&sort_id) {
            self.parent
                .contains_key(&self.db.find_in(self.color, value))
        } else {
            true
        }
    }

    fn children_have_terms(&self, table: TableId, row: &[Value]) -> bool {
        let schema = self.db.schema().table(table);
        row[..schema.key_arity()]
            .iter()
            .zip(schema.columns())
            .all(|(&value, &sort_id)| self.has_term_by_id(value, sort_id))
    }

    // Settle costs before choosing witnesses. Children must already have terms,
    // so equal-cost cycles cannot displace a finite derivation.
    fn bellman_ford(&mut self) {
        // Snapshot non-subsumed rows once so `rows_in` / `Colors::visible` does
        // not re-run on every relaxation pass.
        struct SnapTable {
            table: TableId,
            arity: usize,
            data: Vec<Value>,
        }
        let mut snaps: Vec<SnapTable> = Vec::with_capacity(self.tables.len());
        for &table in &self.tables {
            let arity = self.db.schema().table(table).columns().len();
            let mut data = Vec::new();
            for found in self
                .db
                .rows_in(self.color, table)
                .filter(|r| !r.is_subsumed())
            {
                data.extend(found.values());
            }
            if !data.is_empty() {
                snaps.push(SnapTable { table, arity, data });
            }
        }
        let refine_edges: Vec<(Value, Value)> = self
            .refines
            .into_iter()
            .flat_map(|refines| {
                self.db
                    .rows_in(self.color, refines)
                    .filter(|r| !r.is_subsumed())
                    .map(|found| {
                        (
                            self.db.find_in(self.color, found[0]),
                            self.db.find_in(self.color, found[1]),
                        )
                    })
            })
            .collect();

        let mut child_buf = Vec::new();
        let mut changed = true;
        while changed {
            changed = false;
            for snap in &snaps {
                for row in snap.data.chunks_exact(snap.arity) {
                    let eclass = *row.last().expect("an output");
                    let Some(cost) = self.row_cost_with_buf(snap.table, row, false, &mut child_buf)
                    else {
                        continue;
                    };
                    if self.costs.get(&eclass).is_none_or(|old| cost < *old) {
                        self.costs.insert(eclass, cost);
                        changed = true;
                    }
                }
            }
            for &(spec, target) in &refine_edges {
                if let Some(cost) = self.costs.get(&target).cloned()
                    && self.costs.get(&spec).is_none_or(|old| cost < *old)
                {
                    self.costs.insert(spec, cost);
                    changed = true;
                }
            }
        }
        changed = true;
        while changed {
            changed = false;
            for snap in &snaps {
                for row in snap.data.chunks_exact(snap.arity) {
                    let eclass = *row.last().expect("an output");
                    if self.parent.contains_key(&eclass) {
                        continue;
                    }
                    let best = self.costs.get(&eclass)
                        == self
                            .row_cost_with_buf(snap.table, row, false, &mut child_buf)
                            .as_ref();
                    if best && self.children_have_terms(snap.table, row) {
                        self.parent.insert(eclass, (snap.table, row.to_vec()));
                        changed = true;
                    }
                }
            }
            for &(spec, target) in &refine_edges {
                if !self.parent.contains_key(&spec)
                    && self.costs.get(&spec) == self.costs.get(&target)
                    && let Some(witness) = self.parent.get(&target).cloned()
                {
                    self.parent.insert(spec, witness);
                    changed = true;
                }
            }
        }
    }

    // The term of `value` of `sort`, which must have a cost.
    fn term(
        &self,
        termdag: &mut TermDag,
        value: Value,
        sort: SortId,
        cache: &mut Map<(Value, SortId), TermId>,
    ) -> TermId {
        if let Some(&term) = cache.get(&(value, sort)) {
            return term;
        }
        let arcsort = self.sort(sort);
        let term = if arcsort.is_container_sort() {
            let value = self.container_value(value, arcsort);
            let containers = self.db.container_values();
            let elements = arcsort.inner_values(containers, value);
            let terms = (elements.iter())
                .map(|(s, v)| {
                    self.term(termdag, *v, self.db.sort(s.name()).expect("a sort"), cache)
                })
                .collect();
            arcsort.reconstruct_termdag_container(containers, value, termdag, terms)
        } else if let Some((table, row)) = self
            .parent
            .get(&self.db.find_in(self.color, value))
            .filter(|_| arcsort.is_eq_sort())
        {
            let schema = self.db.schema().table(*table);
            let children = row.iter().zip(schema.columns()).take(schema.key_arity());
            let children = children
                .map(|(&v, &s)| self.term(termdag, v, s, cache))
                .collect();
            termdag.app(schema.name().to_owned(), children)
        } else {
            arcsort.reconstruct_termdag_base(self.db.base_values(), value, termdag)
        };
        cache.insert((value, sort), term);
        term
    }

    /// The best term of `value` of `sort`, if it has one.
    pub fn extract_best_with_sort(
        &self,
        termdag: &mut TermDag,
        value: Value,
        sort: ArcSort,
    ) -> Option<ExtractedTerm<C>> {
        self.best_cached(termdag, &mut Map::default(), value, &sort)
    }

    fn best_cached(
        &self,
        termdag: &mut TermDag,
        cache: &mut Map<(Value, SortId), TermId>,
        value: Value,
        sort: &ArcSort,
    ) -> Option<ExtractedTerm<C>> {
        let value = if sort.is_eq_sort() {
            self.db.find_in(self.color, value)
        } else {
            value
        };
        let cost = self.cost(value, sort)?;
        let term = self.term(termdag, value, self.db.sort(sort.name()).ok()?, cache);
        Some(ExtractedTerm { cost, term })
    }

    /// Up to `nvariants` terms of `value`: its cheapest rows, each with the
    /// best terms of its children. Of a value that is no e-class, its best.
    pub fn extract_variants_with_sort(
        &self,
        termdag: &mut TermDag,
        value: Value,
        nvariants: usize,
        sort: ArcSort,
    ) -> Vec<ExtractedTerm<C>> {
        if nvariants == 0 {
            return Vec::new();
        }
        if !sort.is_eq_sort() {
            return self
                .extract_best_with_sort(termdag, value, sort)
                .into_iter()
                .collect();
        }
        let class = self.db.find_in(self.color, value);
        let mut roots: Vec<(C, String, Vec<Value>, TableId)> = Vec::new();
        for &table in &self.tables {
            for found in self
                .db
                .rows_in(self.color, table)
                .filter(|r| !r.is_subsumed())
            {
                let row: Vec<Value> = found.values().collect();
                if row.last() == Some(&class)
                    && let Some(cost) = self.row_cost(table, &row, false)
                {
                    roots.push((
                        cost,
                        self.db.schema().table(table).name().to_owned(),
                        row,
                        table,
                    ));
                }
            }
        }
        roots.sort_by(|a, b| (&a.0, &a.1, &a.2).cmp(&(&b.0, &b.1, &b.2)));
        roots.truncate(nvariants);
        let mut cache = Map::default();
        let mut variant = |(cost, name, row, table): (C, String, Vec<Value>, TableId),
                           termdag: &mut TermDag| {
            let schema = self.db.schema().table(table);
            let children = row.iter().zip(schema.columns()).take(schema.key_arity());
            let children = children
                .map(|(&v, &s)| self.term(termdag, v, s, &mut cache))
                .collect();
            ExtractedTerm {
                cost,
                term: termdag.app(name, children),
            }
        };
        roots
            .into_iter()
            .map(|root| variant(root, termdag))
            .collect()
    }
}

impl EGraph {
    pub fn extract_best(
        &self,
        roots: Vec<(ArcSort, Value)>,
    ) -> Result<ExtractedTerms<DefaultCost>, Error> {
        self.extract_best_with_cost_model(roots, DEFAULT_COST_MODEL)
    }

    pub fn extract_best_with_cost_model<C: Cost, M: TreeCostModel<C>>(
        &self,
        roots: Vec<(ArcSort, Value)>,
        cost_model: M,
    ) -> Result<ExtractedTerms<C>, Error> {
        let extractor = TreeExtractor::with_cost_model(&self.db, cost_model);
        let (mut termdag, mut cache) = (TermDag::default(), Map::default());
        let terms = (roots.into_iter())
            .map(|(sort, value)| extractor.best_cached(&mut termdag, &mut cache, value, &sort))
            .collect();
        Ok(ExtractedTerms { termdag, terms })
    }

    pub fn extract_variants(
        &self,
        roots: Vec<(ArcSort, Value)>,
        nvariants: usize,
    ) -> Result<ExtractedTermVariants<DefaultCost>, Error> {
        self.extract_variants_with_cost_model(roots, nvariants, DEFAULT_COST_MODEL)
    }

    pub fn extract_variants_with_cost_model<C: Cost, M: TreeCostModel<C>>(
        &self,
        roots: Vec<(ArcSort, Value)>,
        nvariants: usize,
        cost_model: M,
    ) -> Result<ExtractedTermVariants<C>, Error> {
        let extractor = TreeExtractor::with_cost_model(&self.db, cost_model);
        let mut termdag = TermDag::default();
        let variants = (roots.into_iter())
            .map(|(sort, value)| {
                extractor.extract_variants_with_sort(&mut termdag, value, nvariants, sort)
            })
            .collect();
        Ok(ExtractedTermVariants { termdag, variants })
    }

    /// The best term of one value under the default cost model.
    pub fn extract_value(
        &self,
        sort: &ArcSort,
        value: Value,
    ) -> Result<(TermDag, TermId, DefaultCost), Error> {
        let mut extracted = self.extract_best(vec![(sort.clone(), value)])?;
        let missing = || Error::ExtractError(format!("no term of sort {}", sort.name()));
        let root = extracted.terms.pop().flatten().ok_or_else(missing)?;
        Ok((extracted.termdag, root.term, root.cost))
    }

    /// Terms of up to `n` rows of a table, subsumed ones included, and of
    /// their outputs if asked.
    pub fn function_to_dag(
        &self,
        sym: &str,
        n: usize,
        include_output: bool,
    ) -> Result<RowTerms, Error> {
        let table = self.db.table(sym)?;
        let schema = self.db.schema().table(table);
        let extractor = Extractor::new(&self.db);
        let (mut termdag, mut inputs, mut outputs) = (TermDag::default(), Vec::new(), Vec::new());
        let term = |termdag: &mut TermDag, value: Value, sort: SortId| {
            let sort = self.db.schema().sort(sort).arcsort().clone();
            let found = extractor.extract_best_with_sort(termdag, value, sort);
            found.map_or_else(
                || termdag.var("Unextractable".to_owned()),
                |found| found.term,
            )
        };
        for row in self.db.rows(table).take(n) {
            let row: Vec<Value> = row.values().collect();
            let keys = row.iter().zip(schema.columns()).take(schema.key_arity());
            let children = keys
                .map(|(&value, &sort)| term(&mut termdag, value, sort))
                .collect();
            inputs.push(termdag.app(sym.to_owned(), children));
            outputs.push(match row.get(schema.key_arity()) {
                Some(&value) => term(&mut termdag, value, schema.columns()[schema.key_arity()]),
                None => termdag.lit(crate::ast::Literal::Unit),
            });
        }
        Ok((inputs, include_output.then_some(outputs), termdag))
    }

    pub(crate) fn extract_command(
        &mut self,
        _span: Span,
        expr: &Expr,
        variants: &Expr,
    ) -> Result<Vec<CommandOutput>, Error> {
        let (sort, value) = self.eval_expr(expr)?;
        let (_, n) = self.eval_expr(variants)?;
        let n: i64 = self.value_to_base(n);
        if n == 0 {
            let (termdag, term, cost) = self.extract_value(&sort, value)?;
            return Ok(vec![CommandOutput::ExtractBest(termdag, cost, term)]);
        }
        let n = usize::try_from(n)
            .map_err(|_| Error::ExtractError("a negative number of variants".to_owned()))?;
        let mut extracted = self.extract_variants(vec![(sort, value)], n)?;
        let terms = extracted
            .variants
            .remove(0)
            .into_iter()
            .map(|variant| variant.term)
            .collect();
        Ok(vec![CommandOutput::ExtractVariants(
            extracted.termdag,
            terms,
        )])
    }
}

/// Which root rows [`Database::commit_extracted_in`] extracts and rewrites in place.
#[derive(Clone, Debug)]
pub enum ExtractRoot {
    /// Every live row of `table` in the color (function or relation).
    Table(TableId),
    /// One entry of a function table, identified by its base key columns.
    Key(TableId, Vec<Value>),
}

type IdSet = HashSet<u32, FxBuildHasher>;

enum ExtractedNode {
    Base(Value),
    Leaf {
        sort: SortId,
        old: Value,
    },
    Container {
        sort: SortId,
        elems: Vec<usize>,
    },
    Ctor {
        table: TableId,
        old: Value,
        origin: Value,
        children: Vec<usize>,
    },
}

enum RootPlan {
    FunctionTable {
        table: TableId,
        old_rows: Vec<(Vec<Value>, Value)>,
        new_rows: Vec<(Vec<usize>, usize)>,
    },
    RelationTable {
        table: TableId,
        old_rows: Vec<Vec<Value>>,
        new_rows: Vec<Vec<usize>>,
    },
    FunctionKey {
        table: TableId,
        key: Vec<Value>,
        old_out: Option<Value>,
        new_out: usize,
    },
}

#[derive(Clone)]
enum CarryCell {
    Raw(Value),
    Eq(Value),
    Container(SortId, Vec<CarryCell>),
    Ctor(TableId, Vec<CarryCell>),
}

struct CommitPlan {
    nodes: Vec<ExtractedNode>,
    roots: Vec<RootPlan>,
    carried: Vec<(TableId, Vec<CarryCell>)>,
    old_roots: Vec<(SortId, Value)>,
}

struct Materialized {
    values: Vec<Value>,
    color_to_base: Map<u32, Value>,
    new_live: IdSet,
}

impl Database {
    /// Extract optimal terms for `roots` from `color` under `model` and commit
    /// ONLY the extracted DAG in place into the base without copying the
    /// database.
    ///
    /// `color` (and any colors above it) are dropped and all speculative e-class
    /// and container IDs allocated at or after `mark` are reclaimed before
    /// materializing the extracted DAG. Facts in `carried` tables whose
    /// surviving e-classes remain live are remapped and written back; unreachable
    /// base rows previously owned only by replaced `roots` are swept.
    ///
    /// # Panics
    ///
    /// If `color` is the base, another surviving color holds an ID made at or
    /// after `mark`, a base row holds an ID made at or after `mark`, or a
    /// retained container holds an ID made at or after `mark`.
    pub fn commit_extracted_in<C: Cost, M: TreeCostModel<C>>(
        &mut self,
        color: Color,
        mark: u32,
        roots: &[ExtractRoot],
        carried: &[TableId],
        model: M,
    ) -> Result<(), Error> {
        self.commit_extracted_with_refines_in(color, mark, roots, carried, None, model)
    }

    /// Like [`Database::commit_extracted_in`], additionally allowing directed
    /// extraction across `(spec, impl)` pairs in `refines`.
    pub fn commit_extracted_with_refines_in<C: Cost, M: TreeCostModel<C>>(
        &mut self,
        color: Color,
        mark: u32,
        roots: &[ExtractRoot],
        carried: &[TableId],
        refines: Option<TableId>,
        model: M,
    ) -> Result<(), Error> {
        assert_ne!(color, Color::BASE, "the base is no color to commit");
        if !self.colors.contains(color) {
            return Err(Error::Unsupported(
                "cannot commit a dropped color".to_owned(),
            ));
        }
        if self.needs_rebuild() {
            self.rebuild()?;
        }
        self.rebuild_colors()?;
        self.check_commit_bounds(color, mark);

        let plan = self.build_commit_plan(color, mark, roots, carried, refines, model)?;
        let old_base_eclasses = self.collect_base_reachable(&plan.old_roots);

        self.drop_color(color);
        self.containers.truncate(mark);
        self.uf.truncate(mark);

        let materialized = self.materialize_plan(&plan.nodes, mark)?;
        self.apply_root_updates(&plan.roots, &materialized.values)?;
        let carried_set: HashSet<TableId, FxBuildHasher> = carried.iter().copied().collect();
        let truly_dead =
            self.sweep_dead_rows(&old_base_eclasses, &materialized.new_live, &carried_set);
        self.restore_carried(plan.carried, mark, &materialized.color_to_base, &truly_dead)?;
        self.rebuild()
    }

    fn check_commit_bounds(&self, color: Color, mark: u32) {
        self.containers.check_truncate(mark, self.uf.len());
        let gone = self.colors.gone_with(color);
        assert!(
            !self.colors.other_holds_from(&gone, mark),
            "another color holds an id made after the mark"
        );
        assert!(
            self.tables.iter().all(|table| table.holds_none_from(mark)),
            "a base row holds an id made after the mark"
        );
    }

    fn build_commit_plan<C: Cost, M: TreeCostModel<C>>(
        &self,
        color: Color,
        mark: u32,
        roots: &[ExtractRoot],
        carried: &[TableId],
        refines: Option<TableId>,
        model: M,
    ) -> Result<CommitPlan, Error> {
        let extractor = TreeExtractor::with_refines_in(self, color, refines, model);
        let mut nodes = Vec::new();
        let mut memo = Map::default();
        let mut root_plans = Vec::with_capacity(roots.len());
        let mut old_roots = Vec::new();

        for root in roots {
            match root {
                ExtractRoot::Table(table) => {
                    let schema = self.schema().table(*table);
                    match schema.kind() {
                        TableKind::Function => {
                            let keys = schema.key_arity();
                            let cols = schema.columns();
                            let mut old_rows = Vec::new();
                            for row in self.rows(*table) {
                                let cells: Vec<Value> = row.values().collect();
                                for (&c, &s) in cells.iter().zip(cols) {
                                    old_roots.push((s, c));
                                }
                                old_rows.push((cells[..keys].to_vec(), cells[keys]));
                            }
                            let mut new_rows = Vec::new();
                            for row in self.rows_in(color, *table) {
                                let cells: Vec<Value> = row.values().collect();
                                let mut key_idxs = Vec::with_capacity(keys);
                                for (&c, &s) in cells[..keys].iter().zip(cols) {
                                    key_idxs
                                        .push(plan_value(&extractor, c, s, &mut nodes, &mut memo)?);
                                }
                                let out_idx = plan_value(
                                    &extractor,
                                    cells[keys],
                                    cols[keys],
                                    &mut nodes,
                                    &mut memo,
                                )?;
                                new_rows.push((key_idxs, out_idx));
                            }
                            root_plans.push(RootPlan::FunctionTable {
                                table: *table,
                                old_rows,
                                new_rows,
                            });
                        }
                        TableKind::Relation => {
                            let cols = schema.columns();
                            let mut old_rows = Vec::new();
                            for row in self.rows(*table) {
                                let cells: Vec<Value> = row.values().collect();
                                for (&c, &s) in cells.iter().zip(cols) {
                                    old_roots.push((s, c));
                                }
                                old_rows.push(cells);
                            }
                            let mut new_rows = Vec::new();
                            for row in self.rows_in(color, *table) {
                                let mut idxs = Vec::with_capacity(cols.len());
                                for (c, &s) in row.values().zip(cols) {
                                    idxs.push(plan_value(&extractor, c, s, &mut nodes, &mut memo)?);
                                }
                                new_rows.push(idxs);
                            }
                            root_plans.push(RootPlan::RelationTable {
                                table: *table,
                                old_rows,
                                new_rows,
                            });
                        }
                        TableKind::Constructor => {
                            return Err(Error::Unsupported(format!(
                                "cannot use constructor `{}` as an extraction root",
                                schema.name()
                            )));
                        }
                    }
                }
                ExtractRoot::Key(table, key) => {
                    let schema = self.schema().table(*table);
                    if schema.kind() != TableKind::Function {
                        return Err(Error::Unsupported(format!(
                            "root key requires function table, got `{}`",
                            schema.name()
                        )));
                    }
                    if key.len() != schema.key_arity() {
                        return Err(Error::Arity {
                            table: schema.name().to_owned(),
                            expected: schema.key_arity(),
                            found: key.len(),
                        });
                    }
                    let out_sort = schema.columns()[schema.key_arity()];
                    let old_out = self.lookup(*table, key);
                    if let Some(old) = old_out {
                        old_roots.push((out_sort, old));
                    }
                    let color_out =
                        self.lookup_in(color, *table, key)
                            .ok_or_else(|| Error::Missing {
                                table: schema.name().to_owned(),
                            })?;
                    let new_out =
                        plan_value(&extractor, color_out, out_sort, &mut nodes, &mut memo)?;
                    root_plans.push(RootPlan::FunctionKey {
                        table: *table,
                        key: key.clone(),
                        old_out,
                        new_out,
                    });
                }
            }
        }

        let mut planned_eqs = IdSet::default();
        for node in &nodes {
            match node {
                ExtractedNode::Leaf { old, .. } => {
                    planned_eqs.insert(old.raw());
                }
                ExtractedNode::Ctor { old, origin, .. } => {
                    planned_eqs.insert(old.raw());
                    planned_eqs.insert(origin.raw());
                }
                _ => {}
            }
        }
        let carried_rows = snapshot_carried(self, color, mark, carried, &planned_eqs);
        Ok(CommitPlan {
            nodes,
            roots: root_plans,
            carried: carried_rows,
            old_roots,
        })
    }

    fn build_base_ctor_index(&self, ctors: &[TableId]) -> Map<u32, Vec<(TableId, u32)>> {
        let mut index: Map<u32, Vec<(TableId, u32)>> = Map::default();
        for &tid in ctors {
            let table = &self.tables[tid.index()];
            if table.live_len() == 0 {
                continue;
            }
            let keys = table.schema.keys;
            for row in 0..table.len() as u32 {
                if table.is_live(row) {
                    index
                        .entry(table.cell(row, keys))
                        .or_default()
                        .push((tid, row));
                }
            }
        }
        index
    }

    fn collect_base_reachable(&self, roots: &[(SortId, Value)]) -> IdSet {
        let mut seen = IdSet::default();
        let mut stack = Vec::new();
        for &(sort, value) in roots {
            self.push_base_eqs(sort, value, &mut seen, &mut stack);
        }
        let ctors: Vec<TableId> = self
            .schema()
            .tables()
            .filter(|(_, t)| t.kind() == TableKind::Constructor)
            .map(|(id, _)| id)
            .collect();
        let ctor_index = self.build_base_ctor_index(&ctors);
        while let Some(class) = stack.pop() {
            self.push_ctor_children(class, &ctor_index, &mut seen, &mut stack);
        }
        seen
    }

    fn push_base_eqs(&self, sort: SortId, value: Value, seen: &mut IdSet, stack: &mut Vec<u32>) {
        let schema = self.schema().sort(sort);
        match schema.kind() {
            SortKind::Eq => {
                let root = self.find(value).raw();
                if seen.insert(root) {
                    stack.push(root);
                }
            }
            SortKind::Container(_) => {
                let canon = self.find(value);
                for (inner_sort, inner_val) in schema
                    .arcsort()
                    .inner_values(self.container_values(), canon)
                {
                    if let Some(inner_id) = self.schema().sort_named(inner_sort.name()) {
                        self.push_base_eqs(inner_id, inner_val, seen, stack);
                    }
                }
            }
            SortKind::Base(_) => {}
        }
    }

    fn materialize_plan(
        &mut self,
        nodes: &[ExtractedNode],
        mark: u32,
    ) -> Result<Materialized, Error> {
        let mut values = Vec::with_capacity(nodes.len());
        let mut color_to_base = Map::default();
        let mut new_live = IdSet::default();

        for node in nodes {
            let value = match node {
                ExtractedNode::Base(v) => *v,
                ExtractedNode::Leaf { sort, old } => {
                    let v = if old.raw() < mark {
                        self.find(*old)
                    } else {
                        self.fresh(*sort)
                    };
                    color_to_base.insert(old.raw(), v);
                    new_live.insert(v.raw());
                    v
                }
                ExtractedNode::Container { sort, elems } => {
                    let arcsort = self.schema().sort(*sort).arcsort().clone();
                    let make = crate::sort::rebuilt(&arcsort).ok_or_else(|| {
                        Error::Unsupported(format!(
                            "cannot materialize container sort `{}`",
                            arcsort.name()
                        ))
                    })?;
                    let data: Vec<Value> = elems.iter().map(|&idx| values[idx]).collect();
                    make(self, data).ok_or_else(|| {
                        Error::Unsupported(format!(
                            "failed to rebuild container sort `{}`",
                            arcsort.name()
                        ))
                    })?
                }
                ExtractedNode::Ctor {
                    table,
                    old,
                    origin,
                    children,
                } => {
                    let key: Vec<Value> = children.iter().map(|&idx| values[idx]).collect();
                    let v = self.entry(*table, &key)?;
                    color_to_base.insert(old.raw(), v);
                    if origin != old {
                        color_to_base.insert(origin.raw(), v);
                    }
                    new_live.insert(v.raw());
                    v
                }
            };
            values.push(value);
        }
        Ok(Materialized {
            values,
            color_to_base,
            new_live,
        })
    }

    fn apply_root_updates(&mut self, roots: &[RootPlan], values: &[Value]) -> Result<(), Error> {
        for root in roots {
            match root {
                RootPlan::FunctionTable {
                    table,
                    old_rows,
                    new_rows,
                } => {
                    let old_map: Map<&[Value], Value> =
                        old_rows.iter().map(|(k, v)| (k.as_slice(), *v)).collect();
                    let mut new_map: Map<Vec<Value>, Value> = Map::default();
                    for (k_idxs, out_idx) in new_rows {
                        let k: Vec<Value> = k_idxs.iter().map(|&i| values[i]).collect();
                        new_map.insert(k, values[*out_idx]);
                    }
                    for (old_k, old_v) in old_rows {
                        if new_map.get(old_k.as_slice()) != Some(old_v) {
                            self.remove(*table, old_k);
                        }
                    }
                    for (mut k, v) in new_map {
                        if old_map.get(k.as_slice()) != Some(&v) {
                            k.push(v);
                            self.insert(*table, &k)?;
                        }
                    }
                }
                RootPlan::RelationTable {
                    table,
                    old_rows,
                    new_rows,
                } => {
                    let old_set: HashSet<&[Value], FxBuildHasher> =
                        old_rows.iter().map(Vec::as_slice).collect();
                    let mut new_set: HashSet<Vec<Value>, FxBuildHasher> = HashSet::default();
                    for idxs in new_rows {
                        new_set.insert(idxs.iter().map(|&i| values[i]).collect());
                    }
                    for old_r in old_rows {
                        if !new_set.contains(old_r.as_slice()) {
                            self.remove(*table, old_r);
                        }
                    }
                    for new_r in new_set {
                        if !old_set.contains(new_r.as_slice()) {
                            self.insert(*table, &new_r)?;
                        }
                    }
                }
                RootPlan::FunctionKey {
                    table,
                    key,
                    old_out,
                    new_out,
                } => {
                    let new_val = values[*new_out];
                    if *old_out != Some(new_val) {
                        if old_out.is_some() {
                            self.remove(*table, key);
                        }
                        let mut row = key.clone();
                        row.push(new_val);
                        self.insert(*table, &row)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn sweep_dead_rows(
        &mut self,
        old_base_eclasses: &IdSet,
        new_live: &IdSet,
        carried_set: &HashSet<TableId, FxBuildHasher>,
    ) -> IdSet {
        let dead_candidates: IdSet = old_base_eclasses.difference(new_live).copied().collect();
        if dead_candidates.is_empty() {
            return IdSet::default();
        }
        let ctors: Vec<TableId> = (0..self.tables.len())
            .filter(|&t| self.tables[t].schema.kind == TableKind::Constructor)
            .map(TableId::new)
            .collect();
        let protected = self.collect_protected(new_live, &dead_candidates, carried_set, &ctors);
        let truly_dead: IdSet = dead_candidates.difference(&protected).copied().collect();
        if truly_dead.is_empty() {
            return truly_dead;
        }
        let dead_ids = self.close_dead_ids(&truly_dead, &protected, &ctors);
        self.remove_dead_rows(&dead_ids, carried_set);
        truly_dead
    }

    fn collect_protected(
        &self,
        new_live: &IdSet,
        dead_candidates: &IdSet,
        carried_set: &HashSet<TableId, FxBuildHasher>,
        ctors: &[TableId],
    ) -> IdSet {
        let mut protected = new_live.clone();
        let mut stack: Vec<u32> = new_live.iter().copied().collect();
        for t in 0..self.tables.len() {
            let tid = TableId::new(t);
            let table = &self.tables[t];
            if table.live_len() == 0
                || table.schema.ids.is_empty()
                || carried_set.contains(&tid)
                || !matches!(table.schema.kind, TableKind::Function | TableKind::Relation)
            {
                continue;
            }
            for row in 0..table.len() as u32 {
                if !table.is_live(row) {
                    continue;
                }
                for (col, &sort) in table.schema.columns.iter().enumerate() {
                    let cell = Value::new(table.cell(row, col));
                    self.push_base_eqs(sort, cell, &mut protected, &mut stack);
                }
            }
        }

        let ctor_index = self.build_base_ctor_index(ctors);
        let carried_fns: Vec<TableId> = carried_set
            .iter()
            .copied()
            .filter(|&tid| self.tables[tid.index()].schema.kind == TableKind::Function)
            .collect();
        loop {
            while let Some(class) = stack.pop() {
                self.push_ctor_children(class, &ctor_index, &mut protected, &mut stack);
            }
            let before = protected.len();
            for &tid in &carried_fns {
                self.protect_live_fn_outputs(
                    tid,
                    dead_candidates,
                    &ctor_index,
                    &mut protected,
                    &mut stack,
                );
            }
            if protected.len() == before {
                break;
            }
        }
        protected
    }

    fn push_ctor_children(
        &self,
        class: u32,
        ctor_index: &Map<u32, Vec<(TableId, u32)>>,
        seen: &mut IdSet,
        stack: &mut Vec<u32>,
    ) {
        let Some(entries) = ctor_index.get(&class) else {
            return;
        };
        for &(tid, row) in entries {
            let table = &self.tables[tid.index()];
            let keys = table.schema.keys;
            let cols = &table.schema.columns;
            for (col, &sort) in cols[..keys].iter().enumerate() {
                let cell = Value::new(table.cell(row, col));
                self.push_base_eqs(sort, cell, seen, stack);
            }
        }
    }

    fn protect_live_fn_outputs(
        &self,
        tid: TableId,
        dead_candidates: &IdSet,
        ctor_index: &Map<u32, Vec<(TableId, u32)>>,
        protected: &mut IdSet,
        stack: &mut Vec<u32>,
    ) {
        let table = &self.tables[tid.index()];
        if table.live_len() == 0 {
            return;
        }
        let keys = table.schema.keys;
        let cols = &table.schema.columns;
        let out_sort = cols[keys];
        if !matches!(
            self.schema().sort(out_sort).kind(),
            SortKind::Eq | SortKind::Container(_)
        ) {
            return;
        }
        let live_outs: Vec<Value> = (0..table.len() as u32)
            .filter(|&row| {
                table.is_live(row)
                    && cols[..keys].iter().enumerate().all(|(col, &sort)| {
                        self.base_value_alive(
                            sort,
                            Value::new(table.cell(row, col)),
                            dead_candidates,
                            protected,
                            ctor_index,
                        )
                    })
            })
            .map(|row| Value::new(table.cell(row, keys)))
            .collect();
        for out in live_outs {
            self.push_base_eqs(out_sort, out, protected, stack);
        }
    }

    fn close_dead_ids(&self, truly_dead: &IdSet, protected: &IdSet, ctors: &[TableId]) -> IdSet {
        let mut dead_ids = truly_dead.clone();
        loop {
            let before = dead_ids.len();
            let dead_vec: Vec<u32> = dead_ids.iter().copied().collect();
            for cid in self.containers.holding(&dead_vec, &|id| self.uf.find(id)) {
                if !protected.contains(&cid) {
                    dead_ids.insert(cid);
                }
            }
            for &tid in ctors {
                let table = &self.tables[tid.index()];
                if table.live_len() == 0 || table.schema.ids.is_empty() {
                    continue;
                }
                let keys = table.schema.keys;
                for row in 0..table.len() as u32 {
                    if !table.is_live(row) {
                        continue;
                    }
                    let out = table.cell(row, keys);
                    if !protected.contains(&out)
                        && table
                            .schema
                            .ids
                            .iter()
                            .any(|&col| col < keys && dead_ids.contains(&table.cell(row, col)))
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
    }

    fn remove_dead_rows(
        &mut self,
        dead_ids: &IdSet,
        carried_set: &HashSet<TableId, FxBuildHasher>,
    ) {
        for t in 0..self.tables.len() {
            let tid = TableId::new(t);
            let is_ctor = self.tables[t].schema.kind == TableKind::Constructor;
            if !is_ctor && !carried_set.contains(&tid) {
                continue;
            }
            let table = &self.tables[t];
            if table.live_len() == 0 || table.schema.ids.is_empty() {
                continue;
            }
            let keys = table.schema.keys;
            let to_remove: Vec<(u32, u32)> = (0..table.len() as u32)
                .filter(|&row| {
                    table.is_live(row)
                        && table
                            .schema
                            .ids
                            .iter()
                            .any(|&col| dead_ids.contains(&table.cell(row, col)))
                })
                .map(|row| {
                    let key: Vec<u32> = (0..keys).map(|c| table.cell(row, c)).collect();
                    (row, hash_row(&key))
                })
                .collect();
            if to_remove.is_empty() {
                continue;
            }
            for (row, hash) in to_remove {
                self.remove_row(tid, row, hash);
            }
            self.tables[t].maybe_compact();
        }
    }

    fn base_value_alive(
        &self,
        sort: SortId,
        value: Value,
        dead_candidates: &IdSet,
        protected: &IdSet,
        ctor_index: &Map<u32, Vec<(TableId, u32)>>,
    ) -> bool {
        let mut seen = IdSet::default();
        let mut stack = Vec::new();
        self.push_base_eqs(sort, value, &mut seen, &mut stack);
        while let Some(class) = stack.pop() {
            if dead_candidates.contains(&class) && !protected.contains(&class) {
                return false;
            }
            self.push_ctor_children(class, ctor_index, &mut seen, &mut stack);
        }
        true
    }

    fn restore_carried(
        &mut self,
        carried_rows: Vec<(TableId, Vec<CarryCell>)>,
        mark: u32,
        color_to_base: &Map<u32, Value>,
        truly_dead: &IdSet,
    ) -> Result<(), Error> {
        for (table, cells) in carried_rows {
            let Some(row) = cells
                .into_iter()
                .map(|cell| self.resolve_carry_cell(cell, mark, color_to_base, truly_dead))
                .collect::<Option<Vec<Value>>>()
            else {
                continue;
            };
            let schema = self.schema().table(table);
            if schema.kind() == TableKind::Function {
                let keys = schema.key_arity();
                let eager = matches!(
                    schema.merge(),
                    Some(Merge::Prim(..) | Merge::Const(_) | Merge::Function(..))
                );
                if !eager && self.lookup(table, &row[..keys]) == Some(row[keys]) {
                    continue;
                }
            }
            self.insert(table, &row)?;
        }
        Ok(())
    }

    fn resolve_carry_cell(
        &mut self,
        cell: CarryCell,
        mark: u32,
        color_to_base: &Map<u32, Value>,
        truly_dead: &IdSet,
    ) -> Option<Value> {
        match cell {
            CarryCell::Raw(v) => Some(v),
            CarryCell::Eq(c) => color_to_base.get(&c.raw()).copied().or_else(|| {
                (c.raw() < mark && !truly_dead.contains(&c.raw())).then(|| self.find(c))
            }),
            CarryCell::Container(sort, elems) => {
                let data: Vec<Value> = elems
                    .into_iter()
                    .map(|e| self.resolve_carry_cell(e, mark, color_to_base, truly_dead))
                    .collect::<Option<_>>()?;
                let arcsort = self.schema().sort(sort).arcsort().clone();
                crate::sort::rebuilt(&arcsort)?(self, data)
            }
            CarryCell::Ctor(table, children) => {
                let key: Vec<Value> = children
                    .into_iter()
                    .map(|e| self.resolve_carry_cell(e, mark, color_to_base, truly_dead))
                    .collect::<Option<_>>()?;
                self.entry(table, &key).ok()
            }
        }
    }
}

fn plan_value<C: Cost>(
    extractor: &TreeExtractor<'_, C>,
    value: Value,
    sort: SortId,
    nodes: &mut Vec<ExtractedNode>,
    memo: &mut Map<(Value, SortId), usize>,
) -> Result<usize, Error> {
    let arcsort = extractor.sort(sort);
    if arcsort.is_container_sort() {
        let mapped = extractor.container_value(value, arcsort);
        if let Some(&idx) = memo.get(&(mapped, sort)) {
            return Ok(idx);
        }
        if crate::sort::rebuilt(arcsort).is_none() {
            return Err(Error::Unsupported(format!(
                "cannot materialize container sort `{}`",
                arcsort.name()
            )));
        }
        let inner = arcsort.inner_values(extractor.db.container_values(), mapped);
        let mut elems = Vec::with_capacity(inner.len());
        for (elem_sort, elem_val) in inner {
            let elem_sort_id = extractor.db.sort(elem_sort.name())?;
            elems.push(plan_value(extractor, elem_val, elem_sort_id, nodes, memo)?);
        }
        let idx = nodes.len();
        nodes.push(ExtractedNode::Container { sort, elems });
        memo.insert((mapped, sort), idx);
        return Ok(idx);
    }
    if arcsort.is_eq_sort() {
        let canon = extractor.db.find_in(extractor.color, value);
        if let Some(&idx) = memo.get(&(canon, sort)) {
            return Ok(idx);
        }
        if let Some((table, row)) = extractor.parent.get(&canon) {
            let schema = extractor.db.schema().table(*table);
            let mut children = Vec::with_capacity(schema.key_arity());
            for (&child_val, &child_sort) in row[..schema.key_arity()].iter().zip(schema.columns())
            {
                children.push(plan_value(extractor, child_val, child_sort, nodes, memo)?);
            }
            let origin = extractor
                .db
                .find_in(extractor.color, *row.last().expect("an output"));
            let idx = nodes.len();
            nodes.push(ExtractedNode::Ctor {
                table: *table,
                old: canon,
                origin,
                children,
            });
            memo.insert((canon, sort), idx);
            return Ok(idx);
        }
        if extractor.made.contains(&sort) {
            return Err(Error::ExtractError(format!(
                "no term for {canon:?} of sort `{}`",
                arcsort.name()
            )));
        }
        let idx = nodes.len();
        nodes.push(ExtractedNode::Leaf { sort, old: canon });
        memo.insert((canon, sort), idx);
        return Ok(idx);
    }
    if let Some(&idx) = memo.get(&(value, sort)) {
        return Ok(idx);
    }
    let idx = nodes.len();
    nodes.push(ExtractedNode::Base(value));
    memo.insert((value, sort), idx);
    Ok(idx)
}

type CarryCtorIndex = Map<(SortId, u32), Vec<(TableId, Vec<Value>)>>;

fn snapshot_carried(
    db: &Database,
    color: Color,
    mark: u32,
    carried: &[TableId],
    planned_eqs: &IdSet,
) -> Vec<(TableId, Vec<CarryCell>)> {
    let ctors: Vec<TableId> = db
        .schema()
        .tables()
        .filter(|(_, t)| t.kind() == TableKind::Constructor && !t.is_unextractable())
        .map(|(id, _)| id)
        .collect();
    let by_out: OnceCell<CarryCtorIndex> = OnceCell::new();
    let mut memo: Map<(SortId, u32), Option<CarryCell>> = Map::default();
    let mut rows = Vec::new();
    let mut visiting = IdSet::default();
    for &table in carried {
        let cols = db.schema().table(table).columns().to_vec();
        for row in db.rows_in(color, table) {
            visiting.clear();
            let cells: Option<Vec<CarryCell>> = row
                .values()
                .zip(&cols)
                .map(|(v, &s)| {
                    snapshot_carry_cell(
                        db,
                        color,
                        mark,
                        v,
                        s,
                        planned_eqs,
                        &ctors,
                        &by_out,
                        &mut memo,
                        &mut visiting,
                    )
                    .0
                })
                .collect();
            if let Some(cells) = cells {
                rows.push((table, cells));
            }
        }
    }
    rows
}

#[allow(clippy::too_many_arguments)]
fn snapshot_carry_cell(
    db: &Database,
    color: Color,
    mark: u32,
    value: Value,
    sort: SortId,
    planned_eqs: &IdSet,
    ctors: &[TableId],
    by_out: &OnceCell<CarryCtorIndex>,
    memo: &mut Map<(SortId, u32), Option<CarryCell>>,
    visiting: &mut IdSet,
) -> (Option<CarryCell>, bool) {
    let arcsort = db.schema().sort(sort).arcsort();
    if arcsort.is_container_sort() {
        if crate::sort::rebuilt(arcsort).is_none() {
            return (None, false);
        }
        let canon = db.find_in(color, value);
        let mapped = arcsort
            .value_type()
            .and_then(|ty| {
                db.container_values()
                    .lookup_mapped(ty, canon, &|v| db.find_in(color, v))
            })
            .unwrap_or(canon);
        let inner = arcsort.inner_values(db.container_values(), mapped);
        let mut elems = Vec::with_capacity(inner.len());
        let mut hit_cycle = false;
        for (s, v) in inner {
            let Some(sid) = db.schema().sort_named(s.name()) else {
                return (None, hit_cycle);
            };
            let (cell, cyc) = snapshot_carry_cell(
                db,
                color,
                mark,
                v,
                sid,
                planned_eqs,
                ctors,
                by_out,
                memo,
                visiting,
            );
            hit_cycle |= cyc;
            match cell {
                Some(c) => elems.push(c),
                None => return (None, hit_cycle),
            }
        }
        return (Some(CarryCell::Container(sort, elems)), false);
    }
    if arcsort.is_eq_sort() {
        let canon = db.find_in(color, value);
        if canon.raw() < mark || planned_eqs.contains(&canon.raw()) {
            return (Some(CarryCell::Eq(canon)), false);
        }
        if let Some(cached) = memo.get(&(sort, canon.raw())) {
            return (cached.clone(), false);
        }
        if !visiting.insert(canon.raw()) {
            return (None, true);
        }
        let index = by_out.get_or_init(|| {
            let mut map: CarryCtorIndex = Map::default();
            for &table in ctors {
                let schema = db.schema().table(table);
                let keys = schema.key_arity();
                let out_sort = schema.columns()[keys];
                for row in db.rows_in(color, table).filter(|r| !r.is_subsumed()) {
                    let out = db.find_in(color, row[keys]).raw();
                    if out >= mark && !planned_eqs.contains(&out) {
                        let key_vals: Vec<Value> = row.values().take(keys).collect();
                        map.entry((out_sort, out))
                            .or_default()
                            .push((table, key_vals));
                    }
                }
            }
            map
        });
        let mut found = None;
        let mut hit_cycle = false;
        if let Some(candidates) = index.get(&(sort, canon.raw())) {
            for (table, key_vals) in candidates {
                let cols = db.schema().table(*table).columns();
                let mut children = Vec::with_capacity(key_vals.len());
                let mut ok = true;
                for (&v, &s) in key_vals.iter().zip(cols) {
                    let (cell, cyc) = snapshot_carry_cell(
                        db,
                        color,
                        mark,
                        v,
                        s,
                        planned_eqs,
                        ctors,
                        by_out,
                        memo,
                        visiting,
                    );
                    hit_cycle |= cyc;
                    match cell {
                        Some(c) => children.push(c),
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    found = Some(CarryCell::Ctor(*table, children));
                    break;
                }
            }
        }
        visiting.remove(&canon.raw());
        let cycle_out = found.is_none() && hit_cycle;
        if found.is_some() || !hit_cycle {
            memo.insert((sort, canon.raw()), found.clone());
        }
        return (found, cycle_out);
    }
    (Some(CarryCell::Raw(value)), false)
}
