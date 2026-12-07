//! Direct dense arena storage for TIR's live IR alongside `Terms`'s `Table`.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use graphlog_core::{Table, TableBuilder};
use smallvec::SmallVec;
use tir_adt::FxBuildHasher;
use tir_symbolic::term::TermCtors;

use crate::expr::{ExprId, ExprView, MetaEntry};
use crate::value::Use;
use crate::{BlockId, NativeIdentity, OpId, RegionId, TypeId, ValueId};

/// Placement of an operation inside the IR hierarchy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Place {
    Root,
    Block(BlockId),
    Graph(RegionId),
}

/// Defining site of an SSA value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Defines {
    Unbound,
    Result(OpId),
    BlockArg(BlockId),
    RegionPort(RegionId),
}

/// Fixed partition handles for TIR's type-term table inside `Table(0)`.
#[derive(Clone, Copy, Debug)]
pub struct IrCtors {
    pub terms: TermCtors,
}

impl IrCtors {
    /// Registers TIR's type-term partitions on `builder`.
    pub fn register(builder: &mut TableBuilder) -> Self {
        Self {
            terms: TermCtors::register(builder),
        }
    }
}

/// Dense in-memory IR store and def-use indices for a [`Context`](crate::Context).
#[derive(Default)]
pub(crate) struct IrCache {
    pub(crate) ops: Vec<Option<OperationRecord>>,
    pub(crate) regions: Vec<Option<RegionRecord>>,
    pub(crate) blocks: Vec<Option<BlockRecord>>,
    pub(crate) values: Vec<Option<ValueRecord>>,
    pub(crate) expr_views: Vec<ExprView>,
    pub(crate) expr_intern: HashMap<ExprView, ExprId, FxBuildHasher>,
    pub(crate) val_uses: HashMap<ValueId, SmallVec<[Use; 4]>, FxBuildHasher>,
    pub(crate) yield_uses: HashMap<ValueId, SmallVec<[(RegionId, usize); 2]>, FxBuildHasher>,
    pub(crate) kind_to_slot: HashMap<NativeIdentity, u32, FxBuildHasher>,
    pub(crate) slot_to_kind: Vec<NativeIdentity>,
    pub(crate) revision: u64,
}

impl IrCache {
    #[inline]
    pub(crate) fn op(&self, id: OpId) -> Option<&OperationRecord> {
        self.ops.get(id.raw() as usize)?.as_ref()
    }

    #[inline]
    pub(crate) fn op_mut(&mut self, id: OpId) -> Option<&mut OperationRecord> {
        self.ops.get_mut(id.raw() as usize)?.as_mut()
    }

    #[inline]
    pub(crate) fn region(&self, id: RegionId) -> Option<&RegionRecord> {
        self.regions.get(id.raw() as usize)?.as_ref()
    }

    #[inline]
    pub(crate) fn region_mut(&mut self, id: RegionId) -> Option<&mut RegionRecord> {
        self.regions.get_mut(id.raw() as usize)?.as_mut()
    }

    #[inline]
    pub(crate) fn block(&self, id: BlockId) -> Option<&BlockRecord> {
        self.blocks.get(id.raw() as usize)?.as_ref()
    }

    #[inline]
    pub(crate) fn block_mut(&mut self, id: BlockId) -> Option<&mut BlockRecord> {
        self.blocks.get_mut(id.raw() as usize)?.as_mut()
    }

    #[inline]
    pub(crate) fn value(&self, id: ValueId) -> Option<&ValueRecord> {
        self.values.get(id.number() as usize)?.as_ref()
    }

    #[inline]
    pub(crate) fn value_mut(&mut self, id: ValueId) -> Option<&mut ValueRecord> {
        self.values.get_mut(id.number() as usize)?.as_mut()
    }

    #[inline]
    pub(crate) fn expr(&self, id: ExprId) -> &ExprView {
        &self.expr_views[id.raw() as usize]
    }

    pub(crate) fn intern_expr(&mut self, view: ExprView) -> ExprId {
        if let Some(&id) = self.expr_intern.get(&view) {
            return id;
        }
        let id = ExprId::new(self.expr_views.len() as u32);
        self.expr_views.push(view.clone());
        self.expr_intern.insert(view, id);
        id
    }

    pub(crate) fn intern_kind(&mut self, kind: NativeIdentity) -> u32 {
        if let Some(&slot) = self.kind_to_slot.get(&kind) {
            return slot;
        }
        let slot = self.slot_to_kind.len() as u32;
        self.slot_to_kind.push(kind);
        self.kind_to_slot.insert(kind, slot);
        slot
    }

    pub(crate) fn walk_expr(&self, expr: ExprId, visit: &mut impl FnMut(&ExprView)) {
        let Some(view) = self.expr_views.get(expr.raw() as usize) else {
            return;
        };
        visit(view);
        match view {
            ExprView::Option(Some(inner)) => self.walk_expr(*inner, visit),
            ExprView::List(items) | ExprView::Term { args: items, .. } => {
                for &item in items {
                    self.walk_expr(item, visit);
                }
            }
            _ => {}
        }
    }

    pub(crate) fn collect_expr_values(&self, expr: ExprId, out: &mut SmallVec<[ValueId; 4]>) {
        self.walk_expr(expr, &mut |v| {
            if let ExprView::Val(id) = v {
                out.push(*id);
            }
        });
    }

    pub(crate) fn collect_expr_regions(&self, expr: ExprId, out: &mut SmallVec<[RegionId; 2]>) {
        self.walk_expr(expr, &mut |v| {
            if let ExprView::Region(id) = v {
                out.push(*id);
            }
        });
    }

    pub(crate) fn replace_expr_value(
        &mut self,
        expr: ExprId,
        old: ValueId,
        new: ValueId,
    ) -> ExprId {
        let Some(view) = self.expr_views.get(expr.raw() as usize).cloned() else {
            return expr;
        };
        match view {
            ExprView::Val(v) if v == old => self.intern_expr(ExprView::Val(new)),
            ExprView::Option(Some(inner)) => {
                let updated = self.replace_expr_value(inner, old, new);
                if updated == inner {
                    expr
                } else {
                    self.intern_expr(ExprView::Option(Some(updated)))
                }
            }
            ExprView::List(items) => {
                let mut changed = false;
                let updated: Box<[ExprId]> = items
                    .iter()
                    .map(|&item| {
                        let u = self.replace_expr_value(item, old, new);
                        if u != item {
                            changed = true;
                        }
                        u
                    })
                    .collect();
                if changed {
                    self.intern_expr(ExprView::List(updated))
                } else {
                    expr
                }
            }
            ExprView::Term { name, args } => {
                let mut changed = false;
                let updated: Box<[ExprId]> = args
                    .iter()
                    .map(|&arg| {
                        let u = self.replace_expr_value(arg, old, new);
                        if u != arg {
                            changed = true;
                        }
                        u
                    })
                    .collect();
                if changed {
                    self.intern_expr(ExprView::Term {
                        name,
                        args: updated,
                    })
                } else {
                    expr
                }
            }
            _ => expr,
        }
    }
}

/// Live operation record stored in [`IrCache`].
#[derive(Clone, Debug)]
pub(crate) struct OperationRecord {
    pub(crate) kind: NativeIdentity,
    pub(crate) place: Place,
    pub(crate) pos: i64,
    pub(crate) display: i64,
    pub(crate) operands: SmallVec<[ExprId; 4]>,
    pub(crate) results: SmallVec<[ValueId; 2]>,
    pub(crate) meta: SmallVec<[MetaEntry; 2]>,
}

/// Live region record stored in [`IrCache`].
#[derive(Clone, Debug)]
pub(crate) struct RegionRecord {
    pub(crate) is_nodes: bool,
    pub(crate) owner: Option<OpId>,
    pub(crate) slot: i64,
    pub(crate) entry: Option<BlockId>,
    pub(crate) ports: SmallVec<[ValueId; 4]>,
    pub(crate) yields: SmallVec<[ExprId; 2]>,
    /// BlockIds for `Blocks` regions, OpIds for `Nodes` regions.
    pub(crate) members: Vec<u32>,
}

/// Live block record stored in [`IrCache`].
#[derive(Clone, Debug)]
pub(crate) struct BlockRecord {
    pub(crate) region: Option<RegionId>,
    pub(crate) pos: i64,
    pub(crate) args: SmallVec<[ValueId; 4]>,
    pub(crate) ops: Vec<OpId>,
    pub(crate) meta: SmallVec<[MetaEntry; 2]>,
}

/// Live SSA value record stored in [`IrCache`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct ValueRecord {
    pub(crate) ty: TypeId,
    pub(crate) def: Defines,
    pub(crate) slot: u32,
}

// Initializes a fresh `Table` for `Terms` and an empty `IrCache`.
pub(crate) fn init_table() -> (Rc<RefCell<Table>>, IrCtors, RefCell<IrCache>) {
    let mut builder = TableBuilder::new("TIR");
    let ctors = IrCtors::register(&mut builder);
    let table = Rc::new(RefCell::new(builder.build()));
    (table, ctors, RefCell::new(IrCache::default()))
}
