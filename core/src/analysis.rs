//! Memoized IR analyses backed by CDSL programs.

use tir_egglog::Value as EggValue;

use crate::{Context, OpId, PassError, RegionId, db};

#[allow(dead_code)]
pub(crate) mod cfg_analysis {
    include!(concat!(env!("OUT_DIR"), "/analyses.rs"));
}

pub use cfg_analysis::CfgAnalyzeResult as CfgScopeFacts;

/// Read memoized CFG facts for `root` from `core/defs/analysis/cfg.cdsl`.
pub fn cfg_scope(context: &Context, root: OpId) -> Result<CfgScopeFacts, PassError> {
    let revision = context.subtree_revision(root);
    let mut db = context.database_mut();
    cfg_analysis::cfg_analyze(
        &mut db,
        revision,
        cfg_analysis::OperationId::from_raw(root.number()),
    )
    .map_err(|error| PassError::InvalidRuleSet(error.to_string()))
}

pub(crate) fn subtree_ops(context: &Context, roots: &[OpId]) -> Vec<OpId> {
    let scoped = db::reader_at(&mut context.database_mut());
    roots
        .iter()
        .filter(|&&root| context.view().has_operation(root))
        .flat_map(|&root| {
            let mut ops = vec![root];
            for region in context.view().op_regions(root) {
                let mut db = context.database_mut();
                let table = scoped.id(&db).expect("live reader table");
                let index = db.add_kept_index(table, &[1], &[]);
                let key = [db.find(EggValue::new(region.raw()))];
                ops.extend(
                    db.listed(index, &key)
                        .map(|r| OpId::new(db.find(r[0]).raw())),
                );
            }
            ops
        })
        .collect()
}

pub(crate) fn sibling_reads(context: &Context, root: RegionId) -> Vec<(OpId, OpId)> {
    let mut db = context.database_mut();
    let scoped = db::depends_on(&mut db);
    let table = scoped.id(&db).expect("live dependency table");
    let index = db.add_kept_index(table, &[0], &[]);
    let key = [db.find(EggValue::new(root.raw()))];
    db.listed(index, &key)
        .map(|r| {
            (
                OpId::new(db.find(r[1]).raw()),
                OpId::new(db.find(r[2]).raw()),
            )
        })
        .collect()
}
