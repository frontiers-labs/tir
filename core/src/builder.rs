use std::cell::{Cell, RefCell};

use smallvec::SmallVec;

use crate::{
    BlockId, InsertionPoint, NewOp, OpId, RegionId, TypeId, Value, ValueId,
    db::{BlockRecord, Defines, IrCache, OperationRecord, Place, RegionRecord, ValueRecord},
    expr::{ExprId, ExprView, MetaEntry},
    parse::Span,
    ty::Terms,
    value::Use,
    view::IrView,
};

/// Direct construction and mutation handle over the context's live IR store.
#[derive(Clone, Copy)]
pub struct IrBuilder<'a> {
    cache: &'a RefCell<IrCache>,
    terms: &'a Terms,
    origin: &'a Cell<Option<Span>>,
}

impl<'a> IrBuilder<'a> {
    pub(crate) fn new(
        cache: &'a RefCell<IrCache>,
        terms: &'a Terms,
        origin: &'a Cell<Option<Span>>,
    ) -> Self {
        Self {
            cache,
            terms,
            origin,
        }
    }

    fn view(&self) -> IrView<'_> {
        IrView::new(self.cache, self.terms)
    }

    /// Intern a typed expression into the context's expression store.
    pub fn intern_expr(&self, view: ExprView) -> ExprId {
        self.cache.borrow_mut().intern_expr(view)
    }

    /// Set the active source origin span applied to newly created operations.
    pub fn set_origin(&self, location: Option<Span>) -> Option<Span> {
        self.origin.replace(location)
    }

    /// Allocate a fresh SSA value of type `ty`.
    pub fn create_value(&self, ty: TypeId, defining_op: Option<OpId>) -> Value {
        let mut cache = self.cache.borrow_mut();
        let id = ValueId::from_number(cache.values.len() as u32);
        let def = defining_op.map_or(Defines::Unbound, Defines::Result);
        cache.values.push(Some(ValueRecord { ty, def, slot: 0 }));
        cache.revision += 1;
        Value::new(id, ty, defining_op)
    }

    pub(crate) fn create_region(&self) -> RegionId {
        let mut cache = self.cache.borrow_mut();
        let id = RegionId::new(cache.regions.len() as u32);
        cache.regions.push(Some(RegionRecord {
            is_nodes: false,
            owner: None,
            slot: -1,
            entry: None,
            ports: SmallVec::new(),
            yields: SmallVec::new(),
            members: Vec::new(),
        }));
        cache.revision += 1;
        id
    }

    pub(crate) fn create_block(&self, arguments: Vec<Value>) -> BlockId {
        let mut cache = self.cache.borrow_mut();
        let id = BlockId::new(cache.blocks.len() as u32);
        let mut arg_ids: SmallVec<[ValueId; 4]> = SmallVec::with_capacity(arguments.len());
        for (slot, arg) in arguments.into_iter().enumerate() {
            let vid = arg.id();
            arg_ids.push(vid);
            if let Some(vrec) = cache.value_mut(vid) {
                vrec.ty = arg.ty();
                vrec.def = Defines::BlockArg(id);
                vrec.slot = slot as u32;
            }
        }
        cache.blocks.push(Some(BlockRecord {
            region: None,
            pos: -1,
            args: arg_ids,
            ops: Vec::new(),
            meta: SmallVec::new(),
        }));
        cache.revision += 1;
        id
    }

    pub(crate) fn add_block_argument(&self, block: BlockId, arg: Value) {
        let mut cache = self.cache.borrow_mut();
        let Some(slot) = cache.block_mut(block).map(|brec| {
            let slot = brec.args.len() as u32;
            brec.args.push(arg.id());
            slot
        }) else {
            return;
        };
        if let Some(vrec) = cache.value_mut(arg.id()) {
            vrec.ty = arg.ty();
            vrec.def = Defines::BlockArg(block);
            vrec.slot = slot;
        }
        cache.revision += 1;
    }

    pub(crate) fn add_operation(&self, insertion: InsertionPoint, op: NewOp) -> OpId {
        let origin_span = self.origin.get();
        let origin_sym = origin_span.map(|_| self.terms.intern_symbol("origin"));

        let mut cache = self.cache.borrow_mut();
        let id = OpId::new(cache.ops.len() as u32);

        let mut meta: SmallVec<[MetaEntry; 2]> = SmallVec::from_vec(op.meta);
        if let (Some(span), Some(sym)) = (origin_span, origin_sym)
            && !meta.iter().any(|m| m.name == sym)
        {
            let val = cache.intern_expr(ExprView::Int(i64::from(span.0)));
            meta.push(MetaEntry::new(sym, val));
        }

        // Record defining op for each result value.
        for (slot, &vid) in op.results.iter().enumerate() {
            if let Some(vrec) = cache.value_mut(vid) {
                vrec.def = Defines::Result(id);
                vrec.slot = slot as u32;
            }
        }

        // Attach ownership for every RegionId carried inside operands.
        let mut regions: SmallVec<[RegionId; 2]> = SmallVec::new();
        for &expr in &op.operands {
            cache.collect_expr_regions(expr, &mut regions);
        }
        for (slot, &rid) in regions.iter().enumerate() {
            if let Some(rrec) = cache.region_mut(rid) {
                rrec.owner = Some(id);
                rrec.slot = slot as i64;
            }
        }

        // Record SSA def-use edges for every ValueId carried inside operands.
        let mut used: SmallVec<[ValueId; 4]> = SmallVec::new();
        for (slot, &expr) in op.operands.iter().enumerate() {
            used.clear();
            cache.collect_expr_values(expr, &mut used);
            for &vid in &used {
                cache
                    .val_uses
                    .entry(vid)
                    .or_default()
                    .push(Use::new(id, slot));
            }
        }

        // Attach directly at `insertion` in a single write.
        let (place, pos, display) = match insertion {
            InsertionPoint::Root => (Place::Root, 0, 0),
            InsertionPoint::Block { block, position } => {
                if let Some(brec) = cache.block_mut(block) {
                    let pos = position.min(brec.ops.len());
                    if pos == brec.ops.len() {
                        brec.ops.push(id);
                    } else {
                        brec.ops.insert(pos, id);
                    }
                    (Place::Block(block), pos as i64, 0)
                } else {
                    (Place::Root, 0, 0)
                }
            }
            InsertionPoint::Region(region) => {
                if let Some(rrec) = cache.region_mut(region) {
                    let pos = rrec.members.len() as i64;
                    rrec.members.push(id.raw());
                    (Place::Graph(region), pos, pos)
                } else {
                    (Place::Root, 0, 0)
                }
            }
        };

        cache.ops.push(Some(OperationRecord {
            kind: op.declaration,
            place,
            pos,
            display,
            operands: SmallVec::from_vec(op.operands),
            results: SmallVec::from_vec(op.results),
            meta,
        }));
        cache.revision += 1;
        id
    }

    /// Place or move `op` to `insertion`.
    pub fn insert(&self, insertion: InsertionPoint, op: OpId) {
        let mut cache = self.cache.borrow_mut();
        let Some(prev_place) = cache.op(op).map(|r| r.place) else {
            return;
        };

        // Detach from previous container if any.
        match prev_place {
            Place::Root => {}
            Place::Block(prev_b) => {
                if let Some(brec) = cache.block_mut(prev_b) {
                    brec.ops.retain(|&o| o != op);
                }
            }
            Place::Graph(prev_r) => {
                if let Some(rrec) = cache.region_mut(prev_r) {
                    rrec.members.retain(|&o| o != op.raw());
                }
            }
        }

        let (place, pos, display) = match insertion {
            InsertionPoint::Root => (Place::Root, 0, 0),
            InsertionPoint::Block { block, position } => {
                if let Some(brec) = cache.block_mut(block) {
                    let pos = position.min(brec.ops.len());
                    if pos == brec.ops.len() {
                        brec.ops.push(op);
                    } else {
                        brec.ops.insert(pos, op);
                    }
                    (Place::Block(block), pos as i64, 0)
                } else {
                    (prev_place, 0, 0)
                }
            }
            InsertionPoint::Region(region) => {
                if let Some(rrec) = cache.region_mut(region) {
                    let pos = rrec.members.len() as i64;
                    rrec.members.push(op.raw());
                    (Place::Graph(region), pos, pos)
                } else {
                    (prev_place, 0, 0)
                }
            }
        };

        if let Some(rec) = cache.op_mut(op) {
            rec.place = place;
            rec.pos = pos;
            if matches!(place, Place::Graph(_)) {
                rec.display = display;
            }
        }
        cache.revision += 1;
    }

    pub(crate) fn add_block_to_region(&self, region: RegionId, block: BlockId) {
        let mut cache = self.cache.borrow_mut();
        if cache.region(region).is_none() || cache.block(block).is_none() {
            return;
        }
        let pos = {
            let rrec = cache.region_mut(region).expect("region exists");
            let pos = rrec.members.len();
            if rrec.entry.is_none() {
                rrec.entry = Some(block);
            }
            rrec.members.push(block.raw());
            pos as i64
        };
        let brec = cache.block_mut(block).expect("block exists");
        brec.region = Some(region);
        brec.pos = pos;
        cache.revision += 1;
    }

    fn upsert_meta(meta: &mut SmallVec<[MetaEntry; 2]>, sym: tir_adt::Sym, value: ExprId) {
        let entry = MetaEntry::new(sym, value);
        if let Some(existing) = meta.iter_mut().find(|m| m.name == sym) {
            *existing = entry;
        } else {
            meta.push(entry);
        }
    }

    /// Set or replace a typed key-value metadata entry on `op`.
    pub fn set_op_meta(&self, op: OpId, name: &str, value: ExprId) {
        let sym = self.terms.intern_symbol(name);
        let mut cache = self.cache.borrow_mut();
        if let Some(rec) = cache.op_mut(op) {
            Self::upsert_meta(&mut rec.meta, sym, value);
            cache.revision += 1;
        }
    }

    /// Set or replace a typed key-value metadata entry on block `block`.
    pub fn set_block_meta(&self, block: BlockId, name: &str, value: ExprId) {
        let sym = self.terms.intern_symbol(name);
        let mut cache = self.cache.borrow_mut();
        if let Some(rec) = cache.block_mut(block) {
            Self::upsert_meta(&mut rec.meta, sym, value);
            cache.revision += 1;
        }
    }

    /// Replace operand slot `index` of `op` with `new_expr`.
    pub fn set_op_operand(&self, op: OpId, index: usize, new_expr: ExprId) {
        let mut cache = self.cache.borrow_mut();
        let Some(old_expr) = cache.op(op).and_then(|r| r.operands.get(index).copied()) else {
            return;
        };
        let mut old_vals: SmallVec<[ValueId; 4]> = SmallVec::new();
        cache.collect_expr_values(old_expr, &mut old_vals);
        for v in old_vals {
            if let Some(uses) = cache.val_uses.get_mut(&v) {
                uses.retain(|u| !(u.op == op && u.index == index));
            }
        }
        if let Some(rec) = cache.op_mut(op) {
            rec.operands[index] = new_expr;
        }
        let mut new_vals: SmallVec<[ValueId; 4]> = SmallVec::new();
        cache.collect_expr_values(new_expr, &mut new_vals);
        for v in new_vals {
            cache
                .val_uses
                .entry(v)
                .or_default()
                .push(Use::new(op, index));
        }
        cache.revision += 1;
    }

    pub(crate) fn retype_value(&self, vid: ValueId, ty: TypeId) {
        let mut cache = self.cache.borrow_mut();
        if let Some(vrec) = cache.value_mut(vid) {
            vrec.ty = ty;
            cache.revision += 1;
        }
    }

    pub(crate) fn retype_block_argument(&self, block: BlockId, index: usize, ty: TypeId) {
        let mut cache = self.cache.borrow_mut();
        let Some(vid) = cache.block(block).and_then(|b| b.args.get(index).copied()) else {
            return;
        };
        if let Some(vrec) = cache.value_mut(vid) {
            vrec.ty = ty;
            cache.revision += 1;
        }
    }

    pub(crate) fn append_block_argument(&self, block: BlockId, ty: TypeId) -> Value {
        let mut cache = self.cache.borrow_mut();
        let id = ValueId::from_number(cache.values.len() as u32);
        let slot = cache.block_mut(block).map(|brec| {
            let slot = brec.args.len() as u32;
            brec.args.push(id);
            slot
        });
        let (def, slot) = match slot {
            Some(slot) => (Defines::BlockArg(block), slot),
            None => (Defines::Unbound, 0),
        };
        cache.values.push(Some(ValueRecord { ty, def, slot }));
        cache.revision += 1;
        Value::new(id, ty, None)
    }

    pub(crate) fn set_region_nodes(
        &self,
        region: RegionId,
        ports: Vec<Value>,
        ops: Vec<OpId>,
        yields: Vec<ExprId>,
    ) {
        let mut cache = self.cache.borrow_mut();
        let Some(old_yields) = cache.region(region).map(|r| r.yields.clone()) else {
            return;
        };

        for (slot, port) in ports.iter().enumerate() {
            if let Some(vrec) = cache.value_mut(port.id()) {
                vrec.ty = port.ty();
                vrec.def = Defines::RegionPort(region);
                vrec.slot = slot as u32;
            }
        }

        // Detach ops from any previous block container before placing into this graph region.
        for (idx, &op_id) in ops.iter().enumerate() {
            let prev_block = cache.op(op_id).and_then(|r| match r.place {
                Place::Block(b) => Some(b),
                _ => None,
            });
            if let Some(prev_b) = prev_block
                && let Some(brec) = cache.block_mut(prev_b)
            {
                brec.ops.retain(|&o| o != op_id);
            }
            if let Some(orec) = cache.op_mut(op_id) {
                orec.place = Place::Graph(region);
                orec.pos = idx as i64;
                orec.display = idx as i64;
            }
        }

        // Clear any previous yield value uses for this region before recording the new yields.
        let mut yvals: SmallVec<[ValueId; 4]> = SmallVec::new();
        for &old_expr in &old_yields {
            yvals.clear();
            cache.collect_expr_values(old_expr, &mut yvals);
            for &v in &yvals {
                if let Some(uses) = cache.yield_uses.get_mut(&v) {
                    uses.retain(|u| u.0 != region);
                }
            }
        }
        // Record yield value uses.
        for (slot, &expr) in yields.iter().enumerate() {
            yvals.clear();
            cache.collect_expr_values(expr, &mut yvals);
            for &v in &yvals {
                cache.yield_uses.entry(v).or_default().push((region, slot));
            }
        }

        if let Some(rrec) = cache.region_mut(region) {
            rrec.is_nodes = true;
            rrec.entry = None;
            rrec.ports = ports.iter().map(Value::id).collect();
            rrec.members = ops.iter().map(|o| o.raw()).collect();
            rrec.yields = SmallVec::from_vec(yields);
        }
        cache.revision += 1;
    }

    pub(crate) fn set_region_blocks(&self, region: RegionId, blocks: Vec<BlockId>) {
        let mut cache = self.cache.borrow_mut();
        let Some(old_yields) = cache.region(region).map(|r| r.yields.clone()) else {
            return;
        };
        let mut old_yvals: SmallVec<[ValueId; 4]> = SmallVec::new();
        for &expr in &old_yields {
            old_yvals.clear();
            cache.collect_expr_values(expr, &mut old_yvals);
            for &v in &old_yvals {
                if let Some(uses) = cache.yield_uses.get_mut(&v) {
                    uses.retain(|u| u.0 != region);
                }
            }
        }
        for (pos, &blk) in blocks.iter().enumerate() {
            if let Some(brec) = cache.block_mut(blk) {
                brec.region = Some(region);
                brec.pos = pos as i64;
            }
        }
        if let Some(rrec) = cache.region_mut(region) {
            rrec.is_nodes = false;
            rrec.ports.clear();
            rrec.yields.clear();
            rrec.entry = blocks.first().copied();
            rrec.members = blocks.iter().map(|b| b.raw()).collect();
        }
        cache.revision += 1;
    }

    /// Replace every use of `old` with `new` across operations and region yields.
    pub fn replace_all_uses(&self, old: ValueId, new: ValueId) {
        if old == new {
            return;
        }
        let mut cache = self.cache.borrow_mut();
        let op_uses = cache.val_uses.remove(&old).unwrap_or_default();
        let yield_uses = cache.yield_uses.remove(&old).unwrap_or_default();

        for u in op_uses {
            if let Some(old_expr) = cache
                .op(u.op)
                .and_then(|r| r.operands.get(u.index).copied())
            {
                let updated = cache.replace_expr_value(old_expr, old, new);
                if let Some(orec) = cache.op_mut(u.op) {
                    orec.operands[u.index] = updated;
                }
                cache.val_uses.entry(new).or_default().push(u);
            }
        }

        for (region, slot) in yield_uses {
            if let Some(old_expr) = cache
                .region(region)
                .and_then(|r| r.yields.get(slot).copied())
            {
                let updated = cache.replace_expr_value(old_expr, old, new);
                if let Some(rrec) = cache.region_mut(region) {
                    rrec.yields[slot] = updated;
                }
                cache
                    .yield_uses
                    .entry(new)
                    .or_default()
                    .push((region, slot));
            }
        }
        cache.revision += 1;
    }

    // Resolve forward value placeholders created during IR parsing.
    pub(crate) fn bind_forward_values(&self, bindings: &[(ValueId, ValueId)]) {
        for &(placeholder, actual) in bindings {
            self.replace_all_uses(placeholder, actual);
        }
    }

    // Rewrite string label references in parsed assembly instructions to `ExprView::Block`.
    pub(crate) fn resolve_asm_labels(&self, labels: &std::collections::HashMap<String, BlockId>) {
        if labels.is_empty() {
            return;
        }
        let op_ids = self.view().all_live_ops();
        for op_id in op_ids {
            let Some(kind) = self.view().operation_kind(op_id) else {
                continue;
            };
            if kind == crate::backend::SectionOp::native_identity()
                || kind == crate::backend::SymbolOp::native_identity()
                || kind == crate::backend::LiteralOp::native_identity()
                || kind == crate::backend::DataRelocOp::native_identity()
                || kind == crate::backend::SymbolAddressOp::native_identity()
            {
                continue;
            }
            let operands = self.view().op_expr_operands(op_id);
            for (slot, &expr) in operands.iter().enumerate() {
                if let ExprView::String(sym) = self.view().expr(expr) {
                    let text = self.terms.symbol_text(sym);
                    if let Some(&block) = labels.get(&text) {
                        let new_expr = self.intern_expr(ExprView::Block(block));
                        self.set_op_operand(op_id, slot, new_expr);
                    }
                }
            }
        }
    }

    /// Mark an operation (and any operations nested inside its regions) as erased
    /// and detach it from its enclosing block or region.
    pub fn erase_operation(&self, op: OpId) {
        let nested_ops: Vec<OpId> = {
            let view = self.view();
            let mut out = Vec::new();
            for r in view.op_regions(op) {
                if view.region_is_nodes(r) {
                    out.extend(view.region_ops(r));
                } else {
                    for b in view.region_blocks(r) {
                        out.extend(view.block_ops(b));
                    }
                }
            }
            out
        };
        for child in nested_ops.into_iter().rev() {
            if child != op {
                self.erase_operation(child);
            }
        }
        self.erase_operation_shallow(op);
    }

    // Erase only `op` itself without recursively erasing operations inside its
    // child regions (used when those regions have been transferred to a replacement op).
    pub(crate) fn erase_operation_shallow(&self, op: OpId) {
        let mut cache = self.cache.borrow_mut();
        let Some(rec) = cache.ops.get_mut(op.raw() as usize).and_then(Option::take) else {
            return;
        };
        match rec.place {
            Place::Root => {}
            Place::Block(b) => {
                if let Some(brec) = cache.block_mut(b) {
                    brec.ops.retain(|&o| o != op);
                }
            }
            Place::Graph(r) => {
                if let Some(rrec) = cache.region_mut(r) {
                    rrec.members.retain(|&o| o != op.raw());
                }
            }
        }
        let mut vals: SmallVec<[ValueId; 4]> = SmallVec::new();
        for (slot, &expr) in rec.operands.iter().enumerate() {
            vals.clear();
            cache.collect_expr_values(expr, &mut vals);
            for &v in &vals {
                if let Some(uses) = cache.val_uses.get_mut(&v) {
                    uses.retain(|u| !(u.op == op && u.index == slot));
                }
            }
        }
        for &res in &rec.results {
            if let Some(slot) = cache.values.get_mut(res.number() as usize) {
                *slot = None;
            }
        }
        cache.revision += 1;
    }
}
