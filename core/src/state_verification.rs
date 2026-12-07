use std::collections::{HashMap, HashSet};

use crate::{
    BlockId, BranchTerminator, Context, Error, OpId, ResourceAccess, ResourceEffects, ValueId,
    builtin::StateResource,
};

/// Check that no memory state token has incompatible concurrent mutating uses.
pub fn verify_state_forks(context: &Context, root: OpId) -> Result<(), Error> {
    let view = context.view();
    let ops = crate::analysis::subtree_ops(context, &[root]);

    let mut state_values: Vec<ValueId> = Vec::new();
    let mut non_theta_exports: HashSet<ValueId> = HashSet::new();
    let mut theta_pred_exports: Vec<(ValueId, HashSet<OpId>)> = Vec::new();

    for &op_id in &ops {
        for val in view.op_results(op_id) {
            if crate::builtin::StateType::view(view.get_value(val).ty()).is_some() {
                state_values.push(val);
            }
        }
        let is_theta = context.get_op(op_id).is::<crate::scf::LoopOp>();
        for region_id in view.op_regions(op_id) {
            let region = context.get_region(region_id);
            for port in region.ports() {
                if crate::builtin::StateType::view(port.ty()).is_some() {
                    state_values.push(port.id());
                }
            }
            if !region.is_nodes() {
                continue;
            }
            let yields = region.results();
            if is_theta {
                let exit_start = 1 + region.ports().len();
                if let Some(&pred) = yields.first()
                    && yields.len() > exit_start
                {
                    let pred_deps = backward_op_deps(context, pred);
                    for &exit_v in &yields[exit_start..] {
                        if crate::builtin::StateType::view(view.get_value(exit_v).ty()).is_some() {
                            theta_pred_exports.push((exit_v, pred_deps.clone()));
                        }
                    }
                }
            } else {
                for yielded in yields {
                    if crate::builtin::StateType::view(view.get_value(yielded).ty()).is_some() {
                        non_theta_exports.insert(yielded);
                    }
                }
            }
        }
    }

    for val in state_values {
        let mut by_scope: HashMap<Option<BlockId>, (usize, usize, Vec<OpId>)> = HashMap::new();
        if non_theta_exports.contains(&val) {
            by_scope.entry(None).or_default().0 += 1;
        }
        for u in view.uses_of(val) {
            let user = context.get_op(u.op);
            let scope = view.parent_block(u.op);
            if let Some(effects) = user.clone().as_interface::<dyn ResourceEffects>()
                && let Some(mem) = effects
                    .resource_effects()
                    .into_iter()
                    .find(|e| e.resource == StateResource::Memory)
            {
                let entry = by_scope.entry(scope).or_default();
                match mem.access {
                    ResourceAccess::Change => {
                        entry.1 += 1;
                        entry.2.push(u.op);
                    }
                    ResourceAccess::Read => entry.0 += 1,
                }
            } else if user.has_interface::<dyn BranchTerminator>()
                || user.is::<crate::func::ReturnOp>()
            {
                by_scope.entry(scope).or_default().0 += 1;
            }
        }
        for (exported, pred_deps) in &theta_pred_exports {
            if *exported == val
                && let Some(entry) = by_scope.get_mut(&None)
                && entry.2.iter().any(|w| pred_deps.contains(w))
            {
                entry.0 += 1;
            }
        }
        for (readers, writers, _) in by_scope.values() {
            if *writers > 1 || (*writers >= 1 && *readers >= 1) {
                return Err(Error::VerificationError(format!(
                    "state %{} has incompatible concurrent uses",
                    val.number()
                )));
            }
        }
    }
    Ok(())
}

fn backward_op_deps(context: &Context, root_val: ValueId) -> HashSet<OpId> {
    let view = context.view();
    let mut visited = HashSet::new();
    let mut stack = Vec::new();
    if let Some(def) = view.get_value(root_val).defining_op() {
        stack.push(def);
    }
    while let Some(op_id) = stack.pop() {
        if !visited.insert(op_id) {
            continue;
        }
        for operand in view.op_operands(op_id) {
            if let Some(def) = view.get_value(operand).defining_op()
                && !visited.contains(&def)
            {
                stack.push(def);
            }
        }
    }
    visited
}
