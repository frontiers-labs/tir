use crate::{
    Context, OpId, Value,
    attributes::{AttributeValue, NamedAttribute},
};

id_newtype!(BlockId);

/// A reference to a basic block: the context that owns it, and its id.
///
/// Like [`crate::OpHandle`], reads go to the context's storage as they are asked
/// for, so a handle always answers with the block as it stands now. A handle to
/// an erased block reads as a panic, never as some other block: ids are never
/// reused.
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

    pub fn attributes(&self) -> Vec<NamedAttribute> {
        self.context().view().block_attributes(self.id)
    }

    /// The value of the attribute called `name`, resolving the name through the
    /// owning context's interner.
    pub fn attr(&self, name: &str) -> Option<AttributeValue> {
        self.context().view().block_attr(self.id, name)
    }

    pub fn len(&self) -> usize {
        self.op_ids().len()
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
