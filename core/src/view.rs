use std::cell::RefCell;

use smallvec::SmallVec;
use tir_adt::Sym;

use crate::{
    BlockId, InsertionPoint, NativeIdentity, OpId, RegionId,
    db::{Defines, IrCache, OperationRecord, Place},
    expr::{ExprId, ExprView, MetaEntry},
    operation::{ExprIds, RegionIds, ValueIds},
    ty::Terms,
    value::{Use, Value, ValueId},
};

/// Read-only structural query view over the context's live IR store.
#[derive(Clone, Copy)]
pub struct IrView<'a> {
    cache: &'a RefCell<IrCache>,
    terms: &'a Terms,
}

impl<'a> IrView<'a> {
    pub(crate) fn new(cache: &'a RefCell<IrCache>, terms: &'a Terms) -> Self {
        Self { cache, terms }
    }

    pub(crate) fn with_op<R>(&self, id: OpId, f: impl FnOnce(&OperationRecord) -> R) -> Option<R> {
        let cache = self.cache.borrow();
        Some(f(cache.op(id)?))
    }

    pub(crate) fn with_expr<R>(&self, id: ExprId, f: impl FnOnce(&ExprView) -> R) -> R {
        let cache = self.cache.borrow();
        f(cache.expr(id))
    }

    /// Decode a hash-consed typed expression node.
    pub fn expr(&self, id: ExprId) -> ExprView {
        self.cache.borrow().expr(id).clone()
    }

    pub fn has_operation(&self, id: OpId) -> bool {
        self.cache.borrow().op(id).is_some()
    }

    pub fn all_live_ops(&self) -> Vec<OpId> {
        let cache = self.cache.borrow();
        cache
            .ops
            .iter()
            .enumerate()
            .filter_map(|(i, slot)| slot.as_ref().map(|_| OpId::new(i as u32)))
            .collect()
    }

    pub fn has_value(&self, id: ValueId) -> bool {
        self.cache.borrow().value(id).is_some()
    }

    pub fn has_region(&self, id: RegionId) -> bool {
        self.cache.borrow().region(id).is_some()
    }

    pub fn has_block(&self, id: BlockId) -> bool {
        self.cache.borrow().block(id).is_some()
    }

    /// Returns the type-backed [`NativeIdentity`] of a live operation.
    pub fn operation_kind(&self, id: OpId) -> Option<NativeIdentity> {
        Some(self.cache.borrow().op(id)?.kind)
    }

    // Returns the source byte span recorded in `origin` metadata, if any.
    #[allow(dead_code)]
    pub(crate) fn op_location(&self, id: OpId) -> Option<crate::parse::Span> {
        let expr_id = self.op_meta_value(id, "origin")?;
        match self.expr(expr_id) {
            ExprView::Int(n) => u32::try_from(n).ok().map(crate::parse::Span),
            _ => None,
        }
    }

    pub fn get_value(&self, id: ValueId) -> Value {
        let cache = self.cache.borrow();
        let rec = cache.value(id).expect("live value");
        let defining = match rec.def {
            Defines::Result(op) => Some(op),
            _ => None,
        };
        Value::new(id, rec.ty, defining)
    }

    pub fn block_of_argument(&self, id: ValueId) -> Option<BlockId> {
        match self.cache.borrow().value(id)?.def {
            Defines::BlockArg(b) => Some(b),
            _ => None,
        }
    }

    pub fn is_block_argument(&self, id: ValueId) -> bool {
        self.block_of_argument(id).is_some()
    }

    pub fn parent_block(&self, op: OpId) -> Option<BlockId> {
        match self.cache.borrow().op(op)?.place {
            Place::Block(b) => Some(b),
            _ => None,
        }
    }

    pub fn parent_nodes_region(&self, op: OpId) -> Option<RegionId> {
        match self.cache.borrow().op(op)?.place {
            Place::Graph(r) => Some(r),
            _ => None,
        }
    }

    pub fn region_of_op(&self, op: OpId) -> Option<RegionId> {
        let cache = self.cache.borrow();
        match cache.op(op)?.place {
            Place::Graph(r) => Some(r),
            Place::Block(b) => cache.block(b)?.region,
            Place::Root => None,
        }
    }

    pub fn parent_op(&self, op: OpId) -> Option<OpId> {
        self.region_parent_op(self.region_of_op(op)?)
    }

    pub fn parent_region(&self, b: BlockId) -> Option<RegionId> {
        self.cache.borrow().block(b)?.region
    }

    pub(crate) fn region_parent_op(&self, r: RegionId) -> Option<OpId> {
        self.cache.borrow().region(r)?.owner
    }

    pub(crate) fn region_entry(&self, r: RegionId) -> Option<BlockId> {
        self.cache.borrow().region(r)?.entry
    }

    pub(crate) fn region_is_nodes(&self, r: RegionId) -> bool {
        self.cache
            .borrow()
            .region(r)
            .is_some_and(|rec| rec.is_nodes)
    }

    /// All typed expression operands of `op` in positional slot order.
    pub fn op_expr_operands(&self, op: OpId) -> ExprIds {
        self.cache
            .borrow()
            .op(op)
            .map(|r| r.operands.clone())
            .unwrap_or_default()
    }

    fn walk_op_operands(&self, op: OpId, mut visit: impl FnMut(&ExprView)) {
        let cache = self.cache.borrow();
        let Some(rec) = cache.op(op) else {
            return;
        };
        for &expr in &rec.operands {
            cache.walk_expr(expr, &mut visit);
        }
    }

    /// All SSA [`ValueId`]s read by `op` across its typed operands (including
    /// values nested inside `Option`, `List`, or dialect `Term` expressions).
    pub fn op_operands(&self, op: OpId) -> ValueIds {
        let mut out = ValueIds::new();
        self.walk_op_operands(op, |v| {
            if let ExprView::Val(id) = v {
                out.push(*id);
            }
        });
        out
    }

    pub fn op_results(&self, op: OpId) -> ValueIds {
        self.cache
            .borrow()
            .op(op)
            .map(|r| r.results.iter().copied().collect())
            .unwrap_or_default()
    }

    /// All [`RegionId`]s carried by `op`'s typed operands (both direct
    /// `ExprView::Region` operands and `List<Region>` arm lists).
    pub fn op_regions(&self, op: OpId) -> RegionIds {
        let mut out = RegionIds::new();
        self.walk_op_operands(op, |v| {
            if let ExprView::Region(id) = v {
                out.push(*id);
            }
        });
        out
    }

    /// CFG successor blocks and their operand slot indices encoded in `op`'s operands.
    pub fn op_successors(&self, id: OpId) -> Vec<(BlockId, Vec<usize>)> {
        let cache = self.cache.borrow();
        let Some(rec) = cache.op(id) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        let mut val_offset = 0usize;
        for &expr in &rec.operands {
            self.collect_successors(&cache, expr, &mut val_offset, &mut out);
        }
        out
    }

    fn collect_successors(
        &self,
        cache: &IrCache,
        expr: ExprId,
        val_offset: &mut usize,
        out: &mut Vec<(BlockId, Vec<usize>)>,
    ) {
        match cache.expr(expr) {
            ExprView::Val(_) => {
                *val_offset += 1;
            }
            ExprView::Block(b) => {
                out.push((*b, Vec::new()));
            }
            ExprView::Option(Some(inner)) => {
                self.collect_successors(cache, *inner, val_offset, out);
            }
            ExprView::List(items) => {
                for &item in items.iter() {
                    self.collect_successors(cache, item, val_offset, out);
                }
            }
            ExprView::Term { name, args }
                if self.terms.symbol_text(*name) == crate::cfg::TARGET_TERM =>
            {
                if let Some(&first) = args.first()
                    && let ExprView::Block(b) = cache.expr(first)
                {
                    let start = *val_offset;
                    if let Some(&second) = args.get(1)
                        && let ExprView::List(arg_items) = cache.expr(second)
                    {
                        for &a in arg_items.iter() {
                            if matches!(cache.expr(a), ExprView::Val(_)) {
                                *val_offset += 1;
                            }
                        }
                    }
                    out.push((*b, (start..*val_offset).collect()));
                }
            }
            ExprView::Term { args, .. } => {
                for &arg in args.iter() {
                    self.collect_successors(cache, arg, val_offset, out);
                }
            }
            _ => {}
        }
    }

    /// Typed key-value metadata entries attached to `op`.
    pub fn op_meta(&self, op: OpId) -> Vec<MetaEntry> {
        self.cache
            .borrow()
            .op(op)
            .map(|r| r.meta.to_vec())
            .unwrap_or_default()
    }

    /// Looks up one metadata value on `op` by interned [`Sym`].
    pub fn op_meta_sym(&self, op: OpId, name: Sym) -> Option<ExprId> {
        let cache = self.cache.borrow();
        cache
            .op(op)?
            .meta
            .iter()
            .find(|entry| entry.name == name)
            .map(|entry| entry.value)
    }

    /// Looks up one metadata value on `op` by string key.
    pub fn op_meta_value(&self, op: OpId, name: &str) -> Option<ExprId> {
        let sym = self.terms.symbol_lookup(name)?;
        self.op_meta_sym(op, sym)
    }

    /// Typed key-value metadata entries attached to block `b`.
    pub fn block_meta(&self, b: BlockId) -> Vec<MetaEntry> {
        self.cache
            .borrow()
            .block(b)
            .map(|r| r.meta.to_vec())
            .unwrap_or_default()
    }

    /// Looks up one metadata value on block `b` by string key.
    pub fn block_meta_value(&self, b: BlockId, name: &str) -> Option<ExprId> {
        let sym = self.terms.symbol_lookup(name)?;
        let cache = self.cache.borrow();
        cache
            .block(b)?
            .meta
            .iter()
            .find(|entry| entry.name == sym)
            .map(|entry| entry.value)
    }

    fn values_from_ids(cache: &IrCache, ids: &[ValueId]) -> Vec<Value> {
        ids.iter()
            .map(|&id| {
                let vrec = cache.value(id).expect("live value");
                let defining = match vrec.def {
                    Defines::Result(op) => Some(op),
                    _ => None,
                };
                Value::new(id, vrec.ty, defining)
            })
            .collect()
    }

    pub fn block_arguments(&self, block: BlockId) -> Vec<Value> {
        let cache = self.cache.borrow();
        cache
            .block(block)
            .map(|rec| Self::values_from_ids(&cache, &rec.args))
            .unwrap_or_default()
    }

    pub fn region_ports(&self, region: RegionId) -> Vec<Value> {
        let cache = self.cache.borrow();
        cache
            .region(region)
            .map(|rec| Self::values_from_ids(&cache, &rec.ports))
            .unwrap_or_default()
    }

    /// Typed expressions yielded by an unordered `Nodes` region.
    pub fn region_yield_exprs(&self, region: RegionId) -> Vec<ExprId> {
        self.cache
            .borrow()
            .region(region)
            .map(|r| r.yields.to_vec())
            .unwrap_or_default()
    }

    /// SSA values yielded by an unordered `Nodes` region.
    pub fn region_results(&self, region: RegionId) -> Vec<ValueId> {
        let cache = self.cache.borrow();
        let Some(rec) = cache.region(region) else {
            return Vec::new();
        };
        let mut out: SmallVec<[ValueId; 4]> = SmallVec::new();
        for &expr in &rec.yields {
            cache.collect_expr_values(expr, &mut out);
        }
        out.into_vec()
    }

    pub fn block_len(&self, block: BlockId) -> usize {
        self.cache.borrow().block(block).map_or(0, |r| r.ops.len())
    }

    pub fn block_ops(&self, block: BlockId) -> Vec<OpId> {
        self.cache
            .borrow()
            .block(block)
            .map(|r| r.ops.clone())
            .unwrap_or_default()
    }

    pub fn region_ops(&self, region: RegionId) -> Vec<OpId> {
        let cache = self.cache.borrow();
        let Some(rec) = cache.region(region) else {
            return Vec::new();
        };
        if !rec.is_nodes {
            return Vec::new();
        }
        rec.members.iter().copied().map(OpId::new).collect()
    }

    pub fn region_blocks(&self, region: RegionId) -> Vec<BlockId> {
        let cache = self.cache.borrow();
        let Some(rec) = cache.region(region) else {
            return Vec::new();
        };
        if rec.is_nodes {
            return Vec::new();
        }
        rec.members.iter().copied().map(BlockId::new).collect()
    }

    pub fn insertion_point(&self, op: OpId) -> InsertionPoint {
        let cache = self.cache.borrow();
        match cache.op(op).map(|r| r.place) {
            Some(Place::Graph(region)) => InsertionPoint::Region(region),
            Some(Place::Block(block)) => {
                let position = cache
                    .block(block)
                    .map_or(0, |b| b.ops.iter().take_while(|&&held| held != op).count());
                InsertionPoint::Block { block, position }
            }
            _ => InsertionPoint::Root,
        }
    }

    pub fn uses_of(&self, value: ValueId) -> Vec<Use> {
        self.cache
            .borrow()
            .val_uses
            .get(&value)
            .map(|s| s.to_vec())
            .unwrap_or_default()
    }

    pub fn users_of(&self, value: ValueId) -> Vec<OpId> {
        self.uses_of(value).into_iter().map(|u| u.op).collect()
    }

    pub fn use_count(&self, value: ValueId) -> usize {
        self.cache
            .borrow()
            .val_uses
            .get(&value)
            .map_or(0, SmallVec::len)
    }

    pub fn is_used(&self, value: ValueId) -> bool {
        self.use_count(value) > 0
    }

    pub fn result_uses(&self, value: ValueId) -> Vec<(RegionId, usize)> {
        self.cache
            .borrow()
            .yield_uses
            .get(&value)
            .map(|s| s.to_vec())
            .unwrap_or_default()
    }

    pub fn values_among(&self, ids: &[ValueId]) -> ValueIds {
        self.filter_states(ids, false)
    }

    pub fn states_among(&self, ids: &[ValueId]) -> ValueIds {
        self.filter_states(ids, true)
    }

    fn filter_states(&self, ids: &[ValueId], states: bool) -> ValueIds {
        let cache = self.cache.borrow();
        ids.iter()
            .copied()
            .filter(|id| {
                cache
                    .value(*id)
                    .is_some_and(|v| crate::builtin::StateType::view(v.ty).is_some() == states)
            })
            .collect()
    }
}
