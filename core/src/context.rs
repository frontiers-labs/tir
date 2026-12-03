use std::{
    cell::{Cell, Ref, RefCell, RefMut},
    collections::HashSet,
    rc::Rc,
    sync::{Arc, OnceLock, atomic::AtomicU32},
};

use tir_adt::Sym;
use tir_egglog::{Database, DatabaseId, EGraph};

use crate::{
    OpId,
    attributes::{AttributeValue, NamedAttribute},
    block::{BlockHandle, BlockId},
    builder::IrBuilder,
    builtin::BuiltinDialect,
    db,
    dialects::{
        cfg::CfgDialect, fp::FpDialect, func::FuncDialect, scf::ScfDialect, state::StateDialect,
    },
    operation::OpHandle,
    parse::Span,
    ptr::PtrDialect,
    region::{RegionHandle, RegionId},
    registry::Registry,
    schema::OP_SCHEMAS,
    ty::Terms,
    vector::VectorDialect,
    view::IrView,
};

/// A context owns the structural IR relations in its egglog engine.
#[derive(Clone)]
pub struct Context(Rc<Inner>);

impl AsRef<Terms> for Context {
    fn as_ref(&self) -> &Terms {
        self.terms()
    }
}

struct Inner {
    engine: Rc<RefCell<EGraph>>,
    terms: Rc<Terms>,
    next_id: Arc<AtomicU32>,
    origin: Cell<Option<Span>>,
    keys: db::keys::Keys,
    revisions: db::revisions::Revisions,
    registry: RefCell<Registry>,
}

impl Context {
    pub fn new() -> Self {
        let (engine, keys, revisions) = db::init_engine();
        let next_id = Arc::new(AtomicU32::new(0));
        let engine = Rc::new(RefCell::new(engine));
        let terms = Rc::new(Terms::with_engine(engine.clone(), next_id.clone()));
        static UNIQUE_ATTR_NAMES: OnceLock<Vec<&'static str>> = OnceLock::new();
        let attr_names = UNIQUE_ATTR_NAMES.get_or_init(|| {
            let mut seen = HashSet::new();
            let mut names = Vec::new();
            for schema in OP_SCHEMAS {
                for attribute in schema.attributes {
                    if seen.insert(attribute.name) {
                        names.push(attribute.name);
                    }
                }
            }
            names
        });
        for &name in attr_names {
            terms.intern_symbol(name);
        }
        let registry = RefCell::new(Registry::new(terms.clone()));
        Self(Rc::new(Inner {
            engine,
            terms,
            next_id,
            origin: Cell::new(None),
            keys,
            revisions,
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

    /// Borrow the dialect, operation-interface, and type registry.
    pub fn registry(&self) -> Ref<'_, Registry> {
        self.0.registry.borrow()
    }

    /// Borrow the dialect, operation-interface, and type registry mutably.
    pub fn registry_mut(&self) -> RefMut<'_, Registry> {
        self.0.registry.borrow_mut()
    }

    /// Borrow a read-only structural query view over the live IR.
    pub fn view(&self) -> IrView<'_> {
        IrView::new(&self.0.engine, &self.0.keys, &self.0.terms)
    }

    /// Borrow an IR construction and mutation handle.
    pub fn builder(&self) -> IrBuilder<'_> {
        IrBuilder::new(
            &self.0.engine,
            &self.0.keys,
            &self.0.terms,
            &self.0.next_id,
            &self.0.origin,
        )
    }

    // Intern an [`AttributeValue`] into the IR database and return its handle.
    pub(crate) fn encode_attribute(&self, value: crate::attributes::AttributeValue) -> i64 {
        let engine = self.0.engine.borrow();
        crate::db::attribute_store::encode_id(engine.database(), &self.0.next_id, value, None)
    }

    /// Inspect the relations that own the live IR.
    pub fn database(&self) -> Ref<'_, Database> {
        Ref::map(self.0.engine.borrow(), EGraph::database)
    }

    /// Borrow the live IR relations mutably to run a compiled CDSL program.
    pub fn database_mut(&self) -> RefMut<'_, Database> {
        RefMut::map(self.0.engine.borrow_mut(), EGraph::database_mut)
    }

    /// Convert an unshared context into a standalone engine for Egglog experiments.
    /// Returns `None` if another handle still shares the engine.
    pub fn into_egraph(self) -> Option<EGraph> {
        let Inner {
            engine,
            terms,
            registry,
            ..
        } = Rc::into_inner(self.0)?;
        drop(registry);
        drop(terms);
        Rc::into_inner(engine).map(RefCell::into_inner)
    }

    pub(crate) fn egraph(&self) -> RefMut<'_, EGraph> {
        self.0.engine.borrow_mut()
    }

    #[cfg(feature = "interp")]
    pub(crate) fn eqsat_database_with_tables(
        &self,
        tables: &[&tir_egglog::LocalTable],
    ) -> Result<(Database, Vec<tir_egglog::LocalTable>), tir_egglog::Error> {
        self.database().clone_with_local_tables(tables)
    }

    /// A revision that advances whenever facts affecting `root`'s subtree change.
    pub fn subtree_revision(&self, root: OpId) -> u64 {
        let mut db = self.database_mut();
        self.0.revisions.subtree(&mut db, &self.0.keys, root)
    }

    pub(crate) fn ir_revision(&self) -> (DatabaseId, u64) {
        self.0.revisions.all(&self.database())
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

    pub fn named_attribute(&self, name: &str, value: AttributeValue) -> NamedAttribute {
        NamedAttribute::new(self.intern(name), value)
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
