use crate::{
    Context, Error, OpId, ResourceAccess, ResourceEffects, Terminator, builtin::StateResource,
};

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/state_forks.rs"));
}

/// Check concurrent state uses at a lowering boundary.
pub fn verify_state_forks(context: &Context, root: OpId) -> Result<(), Error> {
    match first_conflict(context, root) {
        Ok(None) => Ok(()),
        Ok(Some(value)) => Err(Error::VerificationError(format!(
            "state %{} has incompatible concurrent uses",
            value.raw()
        ))),
        Err(error) => Err(Error::VerificationError(format!(
            "state verification: {error}"
        ))),
    }
}

fn first_conflict(
    context: &Context,
    root: OpId,
) -> Result<Option<generated::ValueId>, Box<dyn std::error::Error>> {
    let root = generated::OperationId::from_raw(root.number());
    let (effect_sites, terminator_sites, mut ties) = {
        let mut db = context.database_mut();
        let mut program = generated::Program::load_local(&mut db, &[])?;
        program.insert_state_root((root,))?;
        program.candidates()?;
        (
            program.effect_site().collect::<Result<Vec<_>, _>>()?,
            program.terminator_site().collect::<Result<Vec<_>, _>>()?,
            program.position_tie().collect::<Result<Vec<_>, _>>()?,
        )
    };

    // The interfaces inspect live operations and cannot borrow the database inside a rule.
    let changes: Vec<_> = effect_sites
        .into_iter()
        .filter(|(id,)| {
            context
                .get_op(OpId::new(id.raw()))
                .as_interface::<dyn ResourceEffects>()
                .and_then(|effects| {
                    effects
                        .resource_effects()
                        .into_iter()
                        .find(|effect| effect.resource == StateResource::Memory)
                })
                .is_some_and(|effect| effect.access == ResourceAccess::Change)
        })
        .collect();
    if changes.is_empty() {
        return Ok(None);
    }
    let edges: Vec<_> = terminator_sites
        .into_iter()
        .filter_map(|(id,)| {
            context
                .get_op(OpId::new(id.raw()))
                .as_interface::<dyn Terminator>()
                .map(|terminator| (id, terminator.successors()))
        })
        .flat_map(|(id, successors)| {
            successors
                .into_iter()
                .map(move |block| (id, generated::BlockId::from_raw(block.number())))
        })
        .collect();
    let ties = if ties.is_empty() {
        Vec::new()
    } else {
        // The graph display index breaks equal positions by their live table row order.
        ties.sort_unstable_by_key(|(op,)| op.raw());
        let db = context.database();
        let operation = crate::db::table_operation(&db)?;
        db.rows(operation)
            .enumerate()
            .filter_map(|(order, row)| {
                let raw = db.find(row[0]).raw();
                ties.binary_search_by_key(&raw, |(op,)| op.raw())
                    .ok()
                    .map(|index| (ties[index].0, order as i64))
            })
            .collect()
    };

    let mut db = context.database_mut();
    let mut program = generated::Program::load_local(&mut db, &[])?;
    program.insert_state_root((root,))?;
    for change in changes {
        program.insert_memory_change(change)?;
    }
    for edge in edges {
        program.insert_terminator_edge(edge)?;
    }
    for tie in ties {
        program.insert_tied_position(tie)?;
    }
    program.verify()?;
    let conflicts = program.state_conflict().collect::<Result<Vec<_>, _>>()?;
    Ok(conflicts
        .into_iter()
        .min_by(|(_, left), (_, right)| left.cmp(right))
        .map(|(value, _)| value))
}
