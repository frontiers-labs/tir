use crate::{
    Context, OpId, Value,
    expr::{ExprId, MetaEntry},
};

id_newtype!(BlockId);

/// A reference to a basic block: the context that owns it, and its id.
#[derive(Clone)]
pub struct BlockHandle {
    pub context: Context,
    pub id: BlockId,
}

impl std::fmt::Debug for BlockHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("BlockHandle").field(&self.id).finish()
    }
}

impl BlockHandle {
    /// Create a detached block in the context.
    pub fn create(context: &Context, arguments: Vec<Value>) -> Self {
        Self {
            context: context.clone(),
            id: context.builder().create_block(arguments),
        }
    }

    fn context(&self) -> Context {
        let context = self.context.clone();
        debug_assert!(
            context.view().has_block(self.id),
            "handle to erased block {:?}",
            self.id
        );
        context
    }

    pub fn id(&self) -> BlockId {
        self.id
    }

    pub fn arguments(&self) -> Vec<Value> {
        self.context().view().block_arguments(self.id)
    }

    pub fn meta(&self) -> Vec<MetaEntry> {
        self.context().view().block_meta(self.id)
    }

    pub fn meta_value(&self, name: &str) -> Option<ExprId> {
        self.context().view().block_meta_value(self.id, name)
    }

    pub fn meta_view(&self, name: &str) -> Option<crate::ExprView> {
        let ctx = self.context();
        let id = ctx.view().block_meta_value(self.id, name)?;
        Some(ctx.view().expr(id))
    }

    pub fn len(&self) -> usize {
        self.context().view().block_len(self.id)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn op_ids(&self) -> Vec<OpId> {
        self.context().view().block_ops(self.id)
    }

    /// The position after this block's current operations.
    pub fn end(&self) -> crate::InsertionPoint {
        crate::InsertionPoint::Block {
            block: self.id,
            position: self.len(),
        }
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = crate::OpHandle> + use<> {
        let context = self.context.clone();
        self.op_ids().into_iter().map(move |id| context.get_op(id))
    }
}
