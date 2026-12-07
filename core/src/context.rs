use std::{
    cell::{Cell, Ref, RefCell, RefMut},
    rc::Rc,
    sync::{Arc, atomic::AtomicU32},
};

use graphlog_core::Table;
use tir_adt::Sym;

use crate::{
    OpId,
    block::{BlockHandle, BlockId},
    builder::IrBuilder,
    builtin::BuiltinDialect,
    db::{self, IrCache, IrCtors},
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
    cache: RefCell<IrCache>,
    terms: Rc<Terms>,
    origin: Cell<Option<Span>>,
    registry: RefCell<Registry>,
}

impl Context {
    pub fn new() -> Self {
        let (table, ctors, cache) = db::init_table();
        let next_entity = Arc::new(AtomicU32::new(0));
        let terms = Rc::new(Terms::with_table(table.clone(), ctors.terms, next_entity));
        let registry = RefCell::new(Registry::new(terms.clone()));
        Self(Rc::new(Inner {
            table,
            ctors,
            cache,
            terms,
            origin: Cell::new(None),
            registry,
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
        IrView::new(&self.0.cache, &self.0.terms)
    }

    /// Borrow an IR construction and mutation handle.
    pub fn builder(&self) -> IrBuilder<'_> {
        IrBuilder::new(&self.0.cache, &self.0.terms, &self.0.origin)
    }

    /// Inspect the backing `graphlog-core` [`Table`].
    pub fn table(&self) -> Ref<'_, Table> {
        self.0.table.borrow()
    }

    pub(crate) fn intern_kind(&self, kind: crate::NativeIdentity) -> u32 {
        self.0.cache.borrow_mut().intern_kind(kind)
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
        self.0.cache.borrow().revision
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
