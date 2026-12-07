use std::collections::BTreeMap;

use crate::{BlockId, Context, OpId, Value, ValueId};

id_newtype!(RegionId);

/// Which kind of body an operation declares for a region.
/// `Any` accepts either, so the parser reads the kind off the
/// text and a walker has to ask.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionKind {
    Blocks,
    Nodes,
    Any,
}

/// A reference to a region: the context that owns it, and its id. Reads answer
/// with the region as it stands now; see [`crate::OpHandle`].
#[derive(Clone)]
pub struct RegionHandle {
    pub context: Context,
    pub id: RegionId,
}

impl std::fmt::Debug for RegionHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("RegionHandle").field(&self.id).finish()
    }
}

impl RegionHandle {
    /// Create a detached region in the context.
    pub fn create(context: &Context) -> Self {
        Self {
            context: context.clone(),
            id: context.builder().create_region(),
        }
    }

    fn context(&self) -> Context {
        let context = self.context.clone();
        debug_assert!(
            context.view().has_region(self.id),
            "handle to erased region {:?}",
            self.id
        );
        context
    }

    pub fn id(&self) -> RegionId {
        self.id
    }

    /// The operation owning this region, if it has been attached to one.
    pub fn parent_op(&self) -> Option<OpId> {
        self.context().view().region_parent_op(self.id)
    }

    /// Whether this region holds an unordered graph rather than blocks.
    pub fn is_nodes(&self) -> bool {
        self.context().view().region_is_nodes(self.id)
    }

    pub fn add_block(&self, id: BlockId) {
        self.context().builder().add_block_to_region(self.id, id);
    }

    pub fn block_ids(&self) -> Vec<BlockId> {
        self.context().view().region_blocks(self.id)
    }

    /// The entry block of an ordered region: where control enters and where its
    /// arguments live.
    pub fn entry_block(&self) -> BlockId {
        self.context()
            .view()
            .region_entry(self.id)
            .expect("ordered region with entry block")
    }

    /// Every operation the region holds, in no particular order for an
    /// unordered region and in block order for an ordered one. What a walk of
    /// the region's contents iterates, whichever kind it is.
    pub fn op_ids(&self) -> Vec<OpId> {
        let context = self.context();
        let view = context.view();
        if view.region_is_nodes(self.id) {
            return view.region_ops(self.id);
        }
        self.block_ids()
            .into_iter()
            .flat_map(|block| view.block_ops(block))
            .collect()
    }

    /// The region's arguments: its own for an unordered region, its entry
    /// block's for an ordered one — the same values either way, so a reader
    /// need not know which kind it holds.
    pub fn ports(&self) -> Vec<Value> {
        let context = self.context();
        let view = context.view();
        if view.region_is_nodes(self.id) {
            return view.region_ports(self.id);
        }
        match self.block_ids().first() {
            Some(entry) => view.block_arguments(*entry),
            None => Vec::new(),
        }
    }

    /// The arguments that are not resource states.
    pub fn value_arguments(&self) -> Vec<Value> {
        self.ports()
            .into_iter()
            .filter(|port| crate::builtin::StateType::view(port.ty()).is_none())
            .collect()
    }

    /// The values an unordered region produces; empty for an ordered one,
    /// which binds its results through its terminator instead.
    pub fn results(&self) -> Vec<ValueId> {
        self.context().view().region_results(self.id)
    }

    /// The results that are not memory states.
    pub fn value_results(&self) -> Vec<ValueId> {
        self.context().view().values_among(&self.results()).to_vec()
    }

    /// The results that are memory states.
    pub fn state_results(&self) -> Vec<ValueId> {
        self.context().view().states_among(&self.results()).to_vec()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = crate::BlockHandle> + use<> {
        let context = self.context.clone();
        self.block_ids()
            .into_iter()
            .map(move |id| context.get_block(id))
    }
}

pub(crate) fn topological_order(
    context: &Context,
    region: RegionId,
) -> Result<Vec<OpId>, crate::Error> {
    let reads = SiblingReads::of_region(context, region);
    let ops = context.get_region(region).op_ids();
    let rank: std::collections::HashMap<OpId, usize> =
        ops.iter().enumerate().map(|(idx, &op)| (op, idx)).collect();
    topological_order_picking(context, region, &reads, |ready| {
        let pick = *ready
            .iter()
            .min_by_key(|op| (rank.get(op).copied().unwrap_or(usize::MAX), **op))?;
        ready.take(&pick)
    })
}

pub(crate) fn shuffled_topological_order(
    context: &Context,
    region: RegionId,
    rng: &mut crate::utils::Rng,
) -> Result<Vec<OpId>, crate::Error> {
    let reads = SiblingReads::of_region(context, region);
    topological_order_picking(context, region, &reads, |ready| {
        if ready.is_empty() {
            return None;
        }
        let pick = *ready.iter().nth(rng.below(ready.len()))?;
        ready.take(&pick)
    })
}

fn topological_order_picking(
    context: &Context,
    region: RegionId,
    reads: &SiblingReads,
    mut pick: impl FnMut(&mut std::collections::BTreeSet<OpId>) -> Option<OpId>,
) -> Result<Vec<OpId>, crate::Error> {
    let ops = context.get_region(region).op_ids();
    let mut readers: BTreeMap<OpId, Vec<OpId>> = BTreeMap::new();
    let mut pending: BTreeMap<OpId, usize> = BTreeMap::new();
    for &op in &ops {
        let mut read = 0;
        for producer in reads.of(op) {
            readers.entry(producer).or_default().push(op);
            read += 1;
        }
        pending.insert(op, read);
    }

    let mut ready: std::collections::BTreeSet<OpId> = pending
        .iter()
        .filter(|(_, count)| **count == 0)
        .map(|(op, _)| *op)
        .collect();
    let mut order = Vec::with_capacity(ops.len());
    while let Some(op) = pick(&mut ready) {
        order.push(op);
        for reader in readers.get(&op).into_iter().flatten() {
            let count = pending.get_mut(reader).expect("reader of a region op");
            *count -= 1;
            if *count == 0 {
                ready.insert(*reader);
            }
        }
    }

    if order.len() == ops.len() {
        return Ok(order);
    }
    let instance = context.get_op(cycle_member(reads, &pending));
    Err(crate::Error::VerificationError(format!(
        "{}.{} closes a dependency cycle",
        instance.dialect(),
        instance.name()
    )))
}

// A value defined under the reader has its producer in another region and
// orders nothing beside the reader.
#[derive(Default)]
pub(crate) struct SiblingReads {
    // Sorted.
    pairs: Vec<(OpId, OpId)>,
}

impl SiblingReads {
    pub(crate) fn of_region(context: &Context, region: RegionId) -> Self {
        Self::sorted(crate::analysis::sibling_reads(context, region))
    }

    fn sorted(mut pairs: Vec<(OpId, OpId)>) -> Self {
        pairs.sort_unstable();
        pairs.dedup();
        Self { pairs }
    }

    pub(crate) fn of(&self, op: OpId) -> impl Iterator<Item = OpId> + '_ {
        let start = self.pairs.partition_point(|pair| pair.0 < op);
        self.pairs[start..]
            .iter()
            .take_while(move |pair| pair.0 == op)
            .map(|pair| pair.1)
    }
}

fn cycle_member(reads: &SiblingReads, pending: &BTreeMap<OpId, usize>) -> OpId {
    let blocked = |op: &OpId| pending.get(op).is_some_and(|count| *count > 0);
    let start = pending
        .keys()
        .filter(|op| blocked(op))
        .min()
        .copied()
        .expect("a short order leaves an operation behind");

    let mut path = vec![start];
    loop {
        let next = reads
            .of(*path.last().unwrap())
            .filter(|input| blocked(input))
            .min()
            .expect("an operation Kahn left pending reads one it also left");
        if let Some(from) = path.iter().position(|op| *op == next) {
            return path[from..]
                .iter()
                .copied()
                .min()
                .expect("a cycle is walked");
        }
        path.push(next);
    }
}
