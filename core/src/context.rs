use std::{
    cell::{Cell, Ref, RefCell, RefMut},
    rc::Rc,
    sync::{Arc, atomic::AtomicU32},
};

use graphlog_core::ops::table as table_ops;
use graphlog_core::{CtorId, Table};
use tir_adt::Sym;

use crate::{
    OpId,
    block::{BlockHandle, BlockId},
    builder::IrBuilder,
    builtin::BuiltinDialect,
    db::{self, IrCtors, IrSeq, KindMap},
    dialects::{
        cfg::CfgDialect, fp::FpDialect, func::FuncDialect, scf::ScfDialect, state::StateDialect,
    },
    expr::{ExprId, ExprView, MetaEntry},
    operation::OpHandle,
    parse::Span,
    ptr::PtrDialect,
    region::{RegionHandle, RegionId},
    registry::Registry,
    ty::Terms,
    vector::VectorDialect,
    view::IrView,
};

/// A context owns the live IR directly inside a [`graphlog_core::Table`].
#[derive(Clone)]
pub struct Context(Rc<Inner>);

impl AsRef<Terms> for Context {
    fn as_ref(&self) -> &Terms {
        self.terms()
    }
}

struct Inner {
    table: Rc<RefCell<Table>>,
    ctors: IrCtors,
    seq: IrSeq,
    kinds: RefCell<KindMap>,
    terms: Rc<Terms>,
    origin: Cell<Option<Span>>,
    registry: RefCell<Registry>,
    synced_kinds: Cell<usize>,
    reg_classes_loaded: Cell<bool>,
}

impl Context {
    pub fn new() -> Self {
        let (table, ctors) = db::init_table();
        let next_entity = Arc::new(AtomicU32::new(0));
        let terms = Rc::new(Terms::with_table(table.clone(), ctors.terms, next_entity));
        let registry = RefCell::new(Registry::new(terms.clone()));
        Self(Rc::new(Inner {
            table,
            ctors,
            seq: IrSeq::default(),
            kinds: RefCell::new(KindMap::default()),
            terms,
            origin: Cell::new(None),
            registry,
            synced_kinds: Cell::new(0),
            reg_classes_loaded: Cell::new(false),
        }))
    }

    pub fn with_default_dialects() -> Self {
        let context = Context::new();
        {
            let mut registry = context.registry_mut();
            registry.register_dialect::<BuiltinDialect>();
            registry.register_dialect::<crate::builtin::TypeDialect>();
            registry.register_dialect::<crate::layout::LayoutDialect>();
            registry.register_dialect::<CfgDialect>();
            registry.register_dialect::<FpDialect>();
            registry.register_dialect::<FuncDialect>();
            registry.register_dialect::<PtrDialect>();
            registry.register_dialect::<ScfDialect>();
            registry.register_dialect::<StateDialect>();
            registry.register_dialect::<VectorDialect>();
            registry.declare_core_types();
        }
        context.init_builtin_tys();
        context
    }

    /// Borrow the dialect, operation-interface, expression-spelling, and type registry.
    pub fn registry(&self) -> Ref<'_, Registry> {
        self.0.registry.borrow()
    }

    /// Borrow the registry mutably.
    pub fn registry_mut(&self) -> RefMut<'_, Registry> {
        self.0.registry.borrow_mut()
    }

    /// Borrow a read-only structural query view over the live IR.
    pub fn view(&self) -> IrView<'_> {
        IrView::new(&self.0.table, self.0.ctors, &self.0.kinds, &self.0.terms)
    }

    /// Borrow an IR construction and mutation handle.
    pub fn builder(&self) -> IrBuilder<'_> {
        IrBuilder::new(
            &self.0.table,
            self.0.ctors,
            &self.0.seq,
            &self.0.kinds,
            &self.0.terms,
            &self.0.origin,
        )
    }

    /// Inspect the backing `graphlog-core` [`Table`].
    pub fn table(&self) -> Ref<'_, Table> {
        self.0.table.borrow()
    }

    #[inline]
    pub(crate) fn table_cell(&self) -> &RefCell<Table> {
        &self.0.table
    }

    #[inline]
    pub(crate) fn lookup_kind_slot(&self, kind: crate::NativeIdentity) -> Option<u32> {
        self.0.kinds.borrow().lookup_slot(kind)
    }

    pub(crate) fn has_op_of_kind(&self, kind: crate::NativeIdentity) -> bool {
        let Some(slot) = self.lookup_kind_slot(kind) else {
            return false;
        };
        let tbl = self.table();
        if let Ok(part) = tbl.partition(self.0.ctors.op_kind) {
            for row in part.live_rows() {
                if part.output(row) == Some(slot) {
                    return true;
                }
            }
        }
        false
    }

    pub(crate) fn intern_kind(&self, kind: crate::NativeIdentity) -> u32 {
        let mut tbl = self.table_mut();
        self.intern_kind_on_table(&mut tbl, kind)
    }

    pub(crate) fn intern_kind_on_table(
        &self,
        table: &mut Table,
        kind: crate::NativeIdentity,
    ) -> u32 {
        let (slot, _) = self.0.kinds.borrow_mut().intern(kind);
        self.sync_kind_facts_on_table(table);
        slot
    }

    pub(crate) fn sync_kind_facts(&self) {
        let total = self.0.kinds.borrow().len();
        if self.0.synced_kinds.get() >= total {
            return;
        }
        let mut tbl = self.table_mut();
        self.sync_kind_facts_on_table(&mut tbl);
    }

    fn sync_kind_facts_on_table(&self, table: &mut Table) {
        let start = self.0.synced_kinds.get();
        let total = self.0.kinds.borrow().len();
        if start >= total {
            return;
        }
        for idx in start..total {
            let kind = self.0.kinds.borrow().kind_at(idx);
            self.record_kind_facts_on_table(table, idx as u32, kind);
        }
        self.0.synced_kinds.set(total);
    }

    fn record_kind_facts_on_table(
        &self,
        table: &mut Table,
        slot: u32,
        kind: crate::NativeIdentity,
    ) {
        let ctors = self.ctors();
        let (
            is_term,
            is_sym,
            is_apply,
            is_call,
            is_cloop,
            is_gamma,
            is_theta,
            is_br,
            is_const,
            is_mread,
            is_mwrite,
            is_palloc,
            has_res,
            mi_info,
        ) = {
            let registry = self.registry();
            let mi_fn = registry.find_op_interface::<dyn crate::backend::MachineInstruction>(kind);
            let mi_info = mi_fn.map(|f| {
                f(OpHandle {
                    context: self.clone(),
                    id: OpId::new(0),
                })
                .info()
            });
            (
                registry
                    .find_op_interface::<dyn crate::Terminator>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::Symbol>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::Apply>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::Callable>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::CountedLoop>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::Gamma>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::Theta>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::BranchTerminator>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::ConstantLike>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::MemoryRead>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::MemoryWrite>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::PromotableAllocation>(kind)
                    .is_some(),
                registry
                    .find_op_interface::<dyn crate::ResourceEffects>(kind)
                    .is_some(),
                mi_info,
            )
        };
        let is_mach = mi_info.is_some();
        let has_change = if has_res {
            if let Some(info) = mi_info {
                info.effects.writes
                    || kind == crate::backend::VcallOp::native_identity()
                    || kind == crate::backend::VcallIndirectOp::native_identity()
            } else {
                !is_mread
            }
        } else {
            false
        };
        let flags: [(bool, CtorId); 15] = [
            (is_term, ctors.kind_is_terminator),
            (is_sym, ctors.kind_is_symbol),
            (is_apply, ctors.kind_is_apply),
            (is_call, ctors.kind_is_callable),
            (is_cloop, ctors.kind_is_counted_loop),
            (is_gamma, ctors.kind_is_gamma),
            (is_theta, ctors.kind_is_theta),
            (is_br, ctors.kind_is_branch_term),
            (is_const, ctors.kind_is_const_like),
            (is_mread, ctors.kind_is_mem_read),
            (is_mwrite, ctors.kind_is_mem_write),
            (is_palloc, ctors.kind_is_promotable_alloc),
            (has_res, ctors.kind_has_resource_effects),
            (has_change, ctors.kind_has_resource_change),
            (is_mach, ctors.kind_is_machine),
        ];
        for (flag, ctor) in flags {
            if flag {
                let _ = table_ops::insert(table, ctor, &[slot], None, &[]);
            }
        }
        let arity = crate::registry::schema_for_kind(kind)
            .map(|s| s.desc.operands.len() as u32)
            .unwrap_or(0);
        let _ = table_ops::insert(table, ctors.kind_arity, &[slot], Some(arity), &[]);
    }

    fn init_builtin_tys(&self) {
        let entries = [
            ("i1", crate::builtin::IntegerType::new(self, 1)),
            ("i32", crate::builtin::IntegerType::new(self, 32)),
            ("i64", crate::builtin::IntegerType::new(self, 64)),
            ("memory", crate::builtin::StateType::memory(self)),
        ];
        let ctors = self.ctors();
        for &(name, ty) in &entries {
            db::record_type_facts(&self.0.table, &ctors, self.terms(), ty);
            let mut tbl = self.table_mut();
            let sid = tbl.intern_string(name);
            let _ = table_ops::insert(&mut tbl, ctors.builtin_ty, &[sid], Some(ty.number()), &[]);
        }
    }

    /// Borrow the backing `graphlog-core` [`Table`] mutably.
    pub fn table_mut(&self) -> RefMut<'_, Table> {
        self.0.table.borrow_mut()
    }

    /// Fixed partition handles inside the backing [`Table`].
    pub fn ctors(&self) -> IrCtors {
        self.0.ctors
    }

    /// Monotonic revision counter that advances on every IR mutation.
    pub fn ir_revision(&self) -> u64 {
        self.0.seq.revision()
    }

    pub(crate) fn sync_ir_after_vm(&self) {
        self.0.seq.sync_ord(&self.0.table.borrow(), &self.0.ctors);
        self.0.seq.bump_revision();
    }

    pub(crate) fn ensure_reg_class_facts(&self) {
        if self.0.reg_classes_loaded.replace(true) {
            return;
        }
        let ctors = self.ctors();
        let mut classes = Vec::new();
        for table in crate::backend::regalloc::REG_CLASS_TABLES {
            for class in *table {
                classes.push(crate::backend::regalloc::RegClassId::new(class));
            }
        }
        for cls in classes {
            let ty = crate::backend::RegClassType::new(self, cls);
            db::record_type_facts(&self.0.table, &ctors, self.terms(), ty);
            let mut tbl = self.table_mut();
            let d_id = tbl.intern_string(cls.dialect());
            let c_id = tbl.intern_string(cls.name());
            let f_id = tbl.intern_string(cls.file());
            let w = u32::from(cls.group_width.max(1));
            let _ = table_ops::insert(
                &mut tbl,
                ctors.reg_class_ty,
                &[d_id, c_id],
                Some(ty.number()),
                &[],
            );
            let _ = table_ops::insert(
                &mut tbl,
                ctors.reg_class_file,
                &[d_id, c_id],
                Some(f_id),
                &[],
            );
            let _ = table_ops::insert(&mut tbl, ctors.reg_class_width, &[d_id, c_id], Some(w), &[]);
            for &r in cls.registers {
                let _ = table_ops::insert(
                    &mut tbl,
                    ctors.reg_class_member,
                    &[d_id, c_id, u32::from(r)],
                    None,
                    &[],
                );
            }
        }
    }

    pub fn terms(&self) -> &Terms {
        &self.0.terms
    }

    pub fn intern(&self, name: &str) -> Sym {
        self.terms().intern_symbol(name)
    }

    pub fn sym(&self, name: &str) -> Option<Sym> {
        self.terms().symbol_lookup(name)
    }

    pub fn resolve(&self, sym: Sym) -> String {
        self.terms().symbol_text(sym)
    }

    pub fn with_symbol<R>(&self, sym: Sym, f: impl FnOnce(&str) -> R) -> R {
        self.terms().with_symbol_text(sym, f)
    }

    pub fn resolve_eq(&self, sym: Sym, expected: &str) -> bool {
        self.terms().symbol_eq(sym, expected)
    }

    /// Intern a typed expression directly into the context's [`Table`].
    pub fn expr(&self, view: ExprView) -> ExprId {
        self.builder().intern_expr(view)
    }

    /// Construct a typed key-value metadata entry.
    pub fn meta(&self, name: &str, value: ExprId) -> MetaEntry {
        MetaEntry::new(self.intern(name), value)
    }

    pub fn get_op(&self, id: OpId) -> OpHandle {
        assert!(self.view().has_operation(id), "live operation {id:?}");
        OpHandle {
            context: self.clone(),
            id,
        }
    }

    #[inline]
    pub(crate) fn get_op_live(&self, id: OpId) -> OpHandle {
        OpHandle {
            context: self.clone(),
            id,
        }
    }

    pub fn get_block(&self, id: BlockId) -> BlockHandle {
        assert!(self.view().has_block(id), "live block {id:?}");
        BlockHandle {
            context: self.clone(),
            id,
        }
    }

    pub fn get_region(&self, id: RegionId) -> RegionHandle {
        assert!(self.view().has_region(id), "live region {id:?}");
        RegionHandle {
            context: self.clone(),
            id,
        }
    }
}

impl Default for Context {
    fn default() -> Self {
        Context::with_default_dialects()
    }
}
